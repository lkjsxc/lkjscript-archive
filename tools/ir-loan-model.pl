#!/usr/bin/perl
# A small loan model, checked against the production ownership checker.
#
# For straight-line functions of checked IR (no if/else/loop/end/break), the
# model computes every live loan exactly. A loan made by `borrow`,
# `slice-borrow` or `view-range` is held by its destination; any value made
# from a live holder that can carry a reference holds it too (whole moves and
# copies, projected leaves, aggregates, the disjoint_mut pair, call results:
# pair transport). A holder ends when dropped, moved out whole or consumed as
# an operand, not at its last mention. A loan lives until every holder ends,
# and while any loan reborrowed through one of its holders lives (the deref
# chain: the owner is reached only through references that may already be
# dropped). Operand positions come from tools/ir-effects.table.
#
# Footprints are (root local, path). Two paths overlap unless their first
# differing step is `field I` against `field J` with I != J; `index` steps
# always overlap (indices are dynamic) and a prefix overlaps its extensions.
#
# Probes, inserted before every instruction after the first loan:
#   borrow NEW shared|mut Q   Q ranges over each earlier loan's place, its
#                             prefixes and the sibling fields along it; the
#                             model predicts E_BORROW iff Q overlaps a live
#                             loan, either side is exclusive, and the loan is
#                             not reached from Q only through a reference
#                             deref (borrowing a reference is no access to
#                             its referent; each access through it is judged)
#   drop ROOT                 for an owned (non-reference) root: E_BORROW iff
#                             any live loan's place starts at ROOT
#   owned arrays              once a slot is vacated (projected move, drop or
#                             drop-if), borrowing a vacant slot, the whole
#                             array or a dynamic index is E_MOVE; field LEN is
#                             E_TYPE; a moved-out value refills exactly a
#                             vacant slot, and an occupied one is E_IR
# Mutants: each later borrow whose place can be retargeted to a same-typed
# candidate that the model says conflicts (or whose shared mode can become
# exclusive and then conflict) must be refused with E_BORROW at that line.
#
# usage: ir-loan-model.pl TABLE COMPILER WORKDIR IR...
use strict;
use warnings;
use Digest::MD5 qw(md5_hex);

my ($table, $compiler, $work, @inputs) = @ARGV;
die "usage: $0 TABLE COMPILER WORKDIR IR...\n" unless @inputs;
my %control = map { $_ => 1 } qw(if else end loop break continue break-to continue-to);

my %ops;
open my $t, '<', $table or die "$table: $!\n";
while (<$t>) {
    next if /^\s*(#|$)/;
    my @w = split;
    next unless $w[0] eq 'op';
    $ops{$w[1]} = [map { [split /:/, $_, 2] } @w[3 .. $#w]];
}
close $t;

my ($checks, @violations, %rows) = (0);

# Decode one instruction into its local mentions and its place, by table row.
sub decode {
    my ($mnemonic, @words) = @_;
    my $fields = $ops{$mnemonic} or die "$mnemonic has no table row\n";
    my (%d, @mentions) = (flags => {});
    for my $f (0 .. $#$fields) {
        my ($name, $role) = @{$fields->[$f]};
        my $last = $f == $#$fields;
        if ($role eq 'uses') {
            my @list = $last ? splice(@words, 0) : (shift @words);
            push @mentions, @list;
            push @{$d{consumed}}, @list;
        } elsif ($role =~ /^place-/) {
            my @place = $last ? splice(@words, 0) : (shift @words);
            $d{place} = [@place];
            push @mentions, $place[0];
            for my $i (0 .. $#place - 1) { push @mentions, $place[$i + 1] if $place[$i] eq 'index'; }
        } elsif ($role =~ /^flag-([^-]+)-/) {
            $d{flags}{$name} = (shift @words) eq $1;
        } elsif ($role eq 'imm') {
            shift @words;
        } else {
            my $local = shift @words;
            $d{$role eq 'def' ? 'def' : 'operand'}{$name} = $local;
            push @mentions, $local unless $role eq 'def';
            push @{$d{consumed}}, $local if $role eq 'use' && !($mnemonic eq 'assign' && $name eq 'src');
        }
    }
    $d{mentions} = [grep { /^\d+$/ } @mentions];
    $d{consumed} = [grep { /^\d+$/ } @{$d{consumed} // []}];
    return \%d;
}

# The checker's first diagnostic for a variant: `ok`, `CODE text` when it is
# at the probe's 9999:1 location, or `elsewhere(...)`. Observations depend only
# on the compiler and the variant, so WORKDIR/loan-observations caches them
# across runs (ablations reuse every observation).
my (%cache, $store);
sub first_diagnostic {
    my $key = md5_hex(join '', @_);
    return $cache{$key} if exists $cache{$key};
    my $file = "$work/loan-probe.lkjir";
    open my $out, '>', $file or die "$file: $!\n";
    print $out @_;
    close $out;
    $checks++;
    my ($first) = grep { /: E_[A-Z_]+/ } split /\n/, `"$compiler" check "$file" --no-store 2>&1`;
    my $result = !defined $first ? 'ok'
        : $first =~ /^\S+?:9999:1: (E_[A-Z_]+ .*)$/ ? $1 : "elsewhere($first)" =~ s/\Q$file\E/PROBE/r;
    return $cache{$key} = $result;
}
$store = "$work/loan-observations";
if (open my $saved, '<', $store) {
    while (<$saved>) { chomp; my ($key, $state) = split /\t/, $_, 2; $cache{$key} = $state; }
    close $saved;
}

sub steps { my @p = @_; my @s; while (@p) { my $w = shift @p; push @s, $w eq 'deref' ? ['deref'] : [$w, shift @p]; } @s }

sub overlap {
    my ($p, $q) = @_;
    return 0 unless $p->[0] eq $q->[0];
    my @a = steps(@$p[1 .. $#$p]);
    my @b = steps(@$q[1 .. $#$q]);
    while (@a && @b) {
        my ($x, $y) = (shift @a, shift @b);
        return 0 if $x->[0] eq 'field' && $y->[0] eq 'field' && $x->[1] != $y->[1];
        return 1 if $x->[0] ne $y->[0];
    }
    return 1;
}

for my $ir (@inputs) {
    open my $in, '<', $ir or die "$ir: $!\n";
    my @lines = <$in>;
    close $in;
    my (@types, $type_end, @functions);
    for my $i (0 .. $#lines) {
        if ($lines[$i] =~ /^type "(?:[^"\\]|\\.)*" (.*)$/) { push @types, [split ' ', $1]; $type_end = $i; }
        $type_end = $i if $lines[$i] =~ /^endtype/;
        if ($lines[$i] =~ /^fn "([^"]+)"/) { push @functions, { name => $1, start => $i, locals => [], body => [] }; }
        next unless @functions;
        my $fn = $functions[-1];
        push @{$fn->{locals}}, [$1, $2] if $lines[$i] =~ /^local "[^"]*" (\d+) (\S+)/;
        $fn->{local_end} = $i if $lines[$i] =~ /^local /;
        push @{$fn->{body}}, $i if $lines[$i] =~ /^@\S+ \S/;
        $fn->{flow} = 1 if $lines[$i] =~ /^@\S+ (\S+)/ && $control{$1};
    }
    # Type of a place, and whether an exclusive borrow of it is well formed.
    my $place_type = sub {
        my ($fn, @place) = @_;
        my ($type, $binding) = @{$fn->{locals}[$place[0]]};
        my $writable = $binding eq 'mut';
        for my $s (steps(@place[1 .. $#place])) {
            my $shape = $types[$type] or return;
            if ($s->[0] eq 'deref') {
                return unless $shape->[0] eq 'ref' || $shape->[0] eq 'box';
                $writable = $shape->[0] eq 'box' ? $writable : $shape->[1] eq 'mut';
                $type = $shape->[-1];
            } elsif ($s->[0] eq 'field' && $shape->[0] eq 'array') {
                return unless $s->[1] < $shape->[2];
                $type = $shape->[1];
            } elsif ($s->[0] eq 'field') {
                return unless $shape->[0] eq 'struct';
                $type = $shape->[3 + 2 * $s->[1]] // return;
            } else {
                return unless $shape->[0] =~ /^(array|vec|slice)$/;
                $type = $shape->[0] eq 'slice' ? $shape->[2] : $shape->[1];
            }
        }
        return ($type, $writable);
    };
    my @extra_types;
    my $ref_type = sub {
        my ($mode, $to) = @_;
        for my $i (0 .. $#types) { return $i if "@{$types[$i]}" eq "ref $mode $to"; }
        push @types, ['ref', $mode, $to];
        push @extra_types, "type \"\$probe$#types\" ref $mode $to\n";
        return $#types;
    };
    my %carry;
    my $carries_ref;
    $carries_ref = sub {
        my $t = shift;
        return $carry{$t} if exists $carry{$t};
        $carry{$t} = 0;
        my $s = $types[$t];
        my @inner = $s->[0] eq 'struct' ? @$s[map { 3 + 2 * $_ } 0 .. (@$s - 3) / 2 - 1]
            : $s->[0] =~ /^(array|vec|box)$/ ? ($s->[1]) : ();
        return $carry{$t} = ($s->[0] =~ /^(ref|guard)$/ || grep { $carries_ref->($_) } @inner) ? 1 : 0;
    };
    for my $fn (@functions) {
        next if $fn->{flow};
        my @body = @{$fn->{body}};
        my @ins = map { my ($m, @w) = split ' ', ($lines[$_] =~ /^@\S+ (.*)$/)[0]; [$m, decode($m, @w)] } @body;
        my (@loans, %gone, %moved_slots, @slot_events);
        my $local_shape = sub { $types[$fn->{locals}[$_[0]][0]] };
        for my $k (0 .. $#ins) {
            my ($m, $d) = @{$ins[$k]};
            my @place = @{$d->{place} // []};
            my $whole = @place == 1;
            # Any value made from a live holder that can carry a reference
            # holds the loan too: whole moves and copies, projected leaves,
            # aggregates, the disjoint_mut pair and call results (transport).
            unless ($m =~ /^(borrow|slice-borrow|view-range)$/) {
                my $dst = $m eq 'assign' ? ($whole ? $place[0] : undef) : $d->{def}{dst};
                if (defined $dst && $carries_ref->($fn->{locals}[$dst][0])) {
                    my @from = $m eq 'assign' ? ($d->{operand}{src}) : @{$d->{mentions}};
                    for my $l (@loans) {
                        next unless grep { exists $l->{holders}{$_} && !defined $l->{ends}{$_} } @from;
                        $l->{holders}{$dst} //= $k;
                    }
                }
            }
            # A holder ends when dropped, moved out whole, or consumed as an
            # operand (a table `use`/`uses` role consumes even a Copy local).
            for my $l (@loans) {
                for my $h (keys %{$l->{holders}}) {
                    next if defined $l->{ends}{$h} || $l->{holders}{$h} >= $k;
                    $l->{ends}{$h} = $k
                        if ($m eq 'drop' && $whole && $place[0] eq $h)
                        || ($m eq 'read' && $whole && $place[0] eq $h && $d->{flags}{moving})
                        || ($m eq 'assign' && $d->{operand}{src} eq $h)
                        || grep { $_ eq $h } @{$d->{consumed}};
                }
            }
            if ($m =~ /^(borrow|slice-borrow|view-range)$/) {
                my $mode = $d->{flags}{mutable} ? 'mut' : 'shared';
                push @loans, { at => $k, mode => $mode, place => [@place], holders => { $d->{def}{dst} => $k }, ends => {} };
            }
            $gone{$place[0]} //= $k if $m eq 'drop' && $whole;
            $gone{$place[0]} //= $k if $m eq 'read' && $d->{flags}{moving} && $whole;
            $gone{$_} //= $k for @{$d->{consumed}}, ($m eq 'assign' ? $d->{operand}{src} : ());
            # Array slot states: a projected move vacates exactly one slot,
            # an assignment to it fills that slot again.
            if (@place == 3 && $place[1] eq 'field' && ($local_shape->($place[0])[0] // '') eq 'array') {
                if ($m eq 'read' && $d->{flags}{moving}) { push @slot_events, [$k, $place[0], $place[2], 1, $d->{def}{dst}]; }
                if ($m eq 'drop' || $m eq 'drop-if') { push @slot_events, [$k, $place[0], $place[2], 1, undef]; }
                if ($m eq 'assign') { push @slot_events, [$k, $place[0], $place[2], 0]; }
            }
        }
        # last[L]: the last probe point (inserted before that instruction) at
        # which loan L is live: until every holder has ended, and while any
        # loan reborrowed through one of its holders lives.
        my @last;
        for my $li (0 .. $#loans) {
            my $l = $loans[$li];
            $last[$li] = $l->{at};
            for my $h (keys %{$l->{holders}}) {
                my $end = $l->{ends}{$h} // $#ins + 1;
                $last[$li] = $end if $end > $last[$li];
            }
        }
        for my $round (0 .. @loans) {
            for my $li (0 .. $#loans) {
                for my $lj (0 .. $#loans) {
                    my $h = $loans[$li]{holders}{$loans[$lj]{place}[0]};
                    $last[$li] = $last[$lj] if defined $h && $h < $loans[$lj]{at} && $last[$lj] > $last[$li];
                }
            }
        }
        my $live_at = sub { my $p = shift; grep { $loans[$_]{at} < $p && $last[$_] >= $p } 0 .. $#loans };
        my $predict = sub {
            my ($p, $mode, @q) = @_;
            for my $li ($live_at->($p)) {
                my $pl = $loans[$li]{place};
                next unless overlap($pl, \@q) && ($mode eq 'mut' || $loans[$li]{mode} eq 'mut');
                # Borrowing a reference itself is no access to its referent;
                # the checker judges each later access made through it.
                my $crosses = 0;
                if (@q < @$pl) {
                    for my $n (scalar(@q) .. $#$pl) {
                        next unless $pl->[$n] eq 'deref';
                        my ($t) = $place_type->($fn, @$pl[0 .. $n - 1]);
                        $crosses = 1 if $types[$t][0] eq 'ref';
                    }
                }
                return 'E_BORROW' unless $crosses;
            }
            return 'ok';
        };
        my $candidates = sub {
            my $p = shift;
            my %c;
            for my $li (grep { $loans[$_]{at} < $p } 0 .. $#loans) {
                my @pl = @{$loans[$li]{place}};
                for my $n (1 .. @pl) {
                    my @q = @pl[0 .. $n - 1];
                    next if $q[-1] eq 'field' || $q[-1] eq 'index';
                    $c{"@q"} = [@q];
                    next unless $n >= 3 && $q[-2] eq 'field';
                    my ($parent) = $place_type->($fn, @q[0 .. $#q - 2]);
                    my $shape = $types[$parent];
                    my $count = $shape->[0] eq 'array' ? $shape->[2] : (@$shape - 3) / 2;
                    for my $f (0 .. $count - 1) { my @s = (@q[0 .. $#q - 1], $f); $c{"@s"} = \@s; }
                }
            }
            # Every local a candidate names (its root and index operands) must
            # still be initialized at the probe.
            return grep {
                my $q = $_;
                my @named = ($q->[0], map { $q->[$_ - 1] eq 'index' ? $q->[$_] : () } 1 .. $#$q);
                !grep { exists $gone{$_} && $gone{$_} < $p } @named
            } values %c;
        };
        my $observe = sub {
            my ($what, $p, $new_local, @probe) = @_;
            my @variant = @lines;
            splice @variant, $body[$p], 0, @probe;
            splice @variant, $fn->{local_end} + 1, 0, $new_local if $new_local;
            splice @variant, $type_end + 1, 0, @extra_types;
            return first_diagnostic(@variant) =~ s/^(E_[A-Z_]+) .*$/$1/r;
        };
        for my $p (1 .. $#ins) {
            next unless grep { $_->{at} < $p } @loans;
            for my $q (sort { "@$a" cmp "@$b" } $candidates->($p)) {
                my ($type, $writable) = $place_type->($fn, @$q) or next;
                for my $mode ('shared', $writable ? 'mut' : ()) {
                    my $n = scalar @{$fn->{locals}};
                    my $local = "local \"\$probe\" " . $ref_type->($mode, $type) . " let\n";
                    my $want = $predict->($p, $mode, @$q);
                    my $got = $observe->('borrow', $p, $local, "\@9999:1 borrow $n $mode @$q\n", "\@9999:2 drop $n\n");
                    $rows{"borrow-$mode"}++;
                    push @violations, "$ir: $fn->{name} point $p borrow $mode @$q: model $want, checker $got" if $want ne $got;
                }
                next unless @$q == 1 && $types[$fn->{locals}[$q->[0]][0]][0] ne 'ref';
                my $want = (grep { $loans[$_]{place}[0] eq $q->[0] } $live_at->($p)) ? 'E_BORROW' : 'ok';
                my $got = $observe->('drop', $p, undef, "\@9999:1 drop $q->[0]\n");
                # Dropping the owner is accepted at the probe when the program
                # only fails later, at its own use of the dropped owner.
                $got = "ok" if $got =~ /^elsewhere/;
                $rows{'drop-owner'}++;
                push @violations, "$ir: $fn->{name} point $p drop $q->[0]: model $want, checker $got" if $want ne $got;
            }
            # Mutants: retarget or strengthen a borrow made at p.
            my ($m, $d) = @{$ins[$p]};
            next unless $m eq 'borrow';
            my $mode = $d->{flags}{mutable} ? 'mut' : 'shared';
            my ($type) = $place_type->($fn, @{$d->{place}});
            my @mutants;
            for my $q ($candidates->($p)) {
                my ($qt, $writable) = $place_type->($fn, @$q) or next;
                next unless defined $qt && $qt == $type && "@$q" ne "@{$d->{place}}";
                push @mutants, [$mode, $q] if $predict->($p, $mode, @$q) eq 'E_BORROW';
            }
            my (undef, $writable) = $place_type->($fn, @{$d->{place}});
            push @mutants, ['mut', $d->{place}] if $mode eq 'shared' && $writable && $predict->($p, 'mut', @{$d->{place}}) eq 'E_BORROW';
            for my $mu (@mutants) {
                my ($mm, $q) = @$mu;
                my $dst = $d->{def}{dst};
                my $type_id = $ref_type->($mm, $place_type->($fn, @$q));
                my @variant = @lines;
                $variant[$body[$p]] = "\@9999:1 borrow $dst $mm @$q\n";
                # The destination keeps its declared type unless the mode changed.
                $variant[$fn->{start} + 1 + $dst] =~ s/^(local "[^"]*" )\d+/$1$type_id/ if $mm ne $mode;
                splice @variant, $type_end + 1, 0, @extra_types;
                my $first = first_diagnostic(@variant);
                $rows{mutant}++;
                next if $first =~ /^E_BORROW /;
                push @violations, "$ir: $fn->{name} mutant $p borrow $mm @$q escaped: $first";
            }
        }
        # Slot probes: once a slot of an owned array is vacated, every slot,
        # the whole array, a dynamic index and an out-of-bounds Field(k) are
        # probed, and each value moved out is put back into each slot.
        my ($usize) = grep { "@{$types[$_]}" eq 'int 64 unsigned' } 0 .. $#types;
        my %arrays = map { $_->[1] => 1 } @slot_events;
        for my $array (sort keys %arrays) {
            my $len = $local_shape->($array)[2];
            my $writable = $fn->{locals}[$array][1] eq 'mut';
            for my $p (1 .. $#ins) {
                next if exists $gone{$array} && $gone{$array} < $p;
                my %vacant;
                my @outs;
                for my $e (grep { $_->[0] < $p && $_->[1] eq $array } @slot_events) {
                    $vacant{$e->[2]} = $e->[3];
                    push @outs, $e->[4] if $e->[3] && defined $e->[4];
                }
                next unless grep { $_ } values %vacant;
                my $n = scalar @{$fn->{locals}};
                my $elem = $local_shape->($array)[1];
                my $probe = sub {
                    my ($kind, $want, $local, $relaxed, @probe) = @_;
                    my $got = $observe->('slot', $p, $local, @probe);
                    $got = 'ok' if $relaxed && $got =~ /^elsewhere/;
                    $rows{$kind}++;
                    push @violations, "$ir: $fn->{name} point $p $kind @probe: model $want, checker $got" =~ s/\n/ /gr if $want ne $got;
                };
                for my $j (0 .. $len) {
                    my $want = $j == $len ? 'E_TYPE' : $vacant{$j} ? 'E_MOVE' : $predict->($p, 'shared', $array, 'field', $j);
                    my $local = $j == $len ? "local \"\$probe\" " . $ref_type->('shared', $elem) . " let\n"
                        : "local \"\$probe\" " . $ref_type->('shared', ($place_type->($fn, $array, 'field', $j))[0]) . " let\n";
                    $probe->('slot-borrow', $want, $local, 0, "\@9999:1 borrow $n shared $array field $j\n", "\@9999:2 drop $n\n");
                }
                my $any = (grep { $_ } values %vacant) ? 'E_MOVE' : 'ok';
                $probe->('slot-whole', $any, "local \"\$probe\" " . $ref_type->('shared', $fn->{locals}[$array][0]) . " let\n", 0,
                    "\@9999:1 borrow $n shared $array\n", "\@9999:2 drop $n\n");
                $probe->('slot-index', $any, "local \"\$probe\" $usize let\nlocal \"\$probe\" " . $ref_type->('shared', $elem) . " let\n", 0,
                    "\@9998:1 int $n 0\n", "\@9999:1 borrow " . ($n + 1) . " shared $array index $n\n", "\@9999:2 drop " . ($n + 1) . "\n", "\@9999:3 drop $n\n")
                    if defined $usize;
                next unless $writable;
                # Values moved out stay available until consumed or moved on.
                for my $out (@outs) {
                    my $holder = $out;
                    for my $k (0 .. $p - 1) {
                        my ($m, $d) = @{$ins[$k]};
                        if ($m eq 'assign' && $d->{operand}{src} eq $holder && @{$d->{place}} == 1) { $holder = $d->{place}[0]; next; }
                        undef $holder, last if grep { $_ eq $holder } @{$d->{consumed}}, ($m eq 'read' && $d->{flags}{moving} ? $d->{place}[0] : ());
                    }
                    next unless defined $holder && grep { $_->[4] && $_->[4] eq $out && $_->[0] < $p } @slot_events;
                    for my $j (0 .. $len) {
                        # A vacant slot takes the value; an occupied one needs
                        # its owner destroyed first (an IR well-formedness rule).
                        my $want = $j == $len ? 'E_TYPE' : $vacant{$j} ? 'ok' : 'E_IR';
                        $probe->('slot-replace', $want, undef, 1, "\@9999:1 assign $holder $array field $j\n");
                    }
                }
            }
        }
    }
}
open my $saved, '>', $store or die "$store: $!\n";
print $saved map { "$_\t$cache{$_}\n" } sort keys %cache;
close $saved;
print STDERR "$_\n" for @violations;
printf "%s ir-loan model: %s, %d checker runs\n", @violations ? 'refused' : 'ok',
    join(' ', map { "$_:$rows{$_}" } sort keys %rows), $checks;
exit(@violations ? 1 : 0);
