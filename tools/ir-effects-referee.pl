#!/usr/bin/perl
# Referee tools/ir-effects.table against the production ownership checker,
# independently of tools/ir-effects.py. For each instruction of checked IR,
# insert `drop LOCAL` probes immediately before and after it, check each
# variant with the compiler, and classify the local from the checker's first
# diagnostic at the probe's unique location: refused E_MOVE (dead), refused
# E_BORROW (loaned), otherwise live. Each table role states what the checker
# must show:
#   def            dead before, live after (the checker's put)
#   use, uses      dead after (consume)
#   observe        same state before and after, not dead
#   place-observe  as observe
#   place-loan     not dead after; loaned after when the place is the whole
#                  local (the drop probe sees that loan)
#   place-write    on a whole local: drop leaves it dead from a non-dead
#                  state, drop-if leaves it dead (it may already be moved),
#                  assign leaves it live, and any other
#                  operation must neither find it dead nor leave it dead or
#                  loaned; on a projected place, not loaned after
#   place-move-F   dead after when F is set, otherwise as observe; a set F on a
#                  projected place is a partial move, judged as place-write
# imm and flag fields name no local. Control rows whose following point is
# unreachable (return, break, continue, break-to, continue-to, trap) are not
# probed; their successors are dead until a structured join makes them live
# again, and nothing at a dead point is judged. A local named by two fields of one instruction is not judged.
#
# A first diagnostic elsewhere is the program's later use of the dropped
# local (E_MOVE or E_BORROW there, so live); any other diagnostic class is
# unexpected and no role accepts it.
#
# Observations depend only on the compiler binary and the IR, never on the
# table, so WORKDIR/observations caches them across runs that share it; the
# cache key includes the compiler's digest.
#
# --require takes mnemonics and MNEMONIC:FIELD pairs. A bare mnemonic must be
# observed; MNEMONIC:FIELD must be observed at that operand field, so a list
# field with no instance cannot pass unjudged.
#
# usage: ir-effects-referee.pl TABLE COMPILER WORKDIR [--require M,M:F,...] IR...
use strict;
use warnings;
use Digest::MD5;

my ($table, $compiler, $work, @rest) = @ARGV;
die "usage: $0 TABLE COMPILER WORKDIR [--require M,M:F,...] IR...\n" unless defined $work && @rest;
my %required;
if ($rest[0] eq '--require') {
    shift @rest;
    $required{$_} = 1 for split /,/, shift @rest;
}
my %skip = map { $_ => 1 } qw(return break continue break-to continue-to trap);

my %ops;
open my $t, '<', $table or die "$table: $!\n";
while (my $line = <$t>) {
    next if $line =~ /^\s*(#|$)/;
    my @w = split ' ', $line;
    next unless $w[0] eq 'op';
    my (undef, $mnemonic, undef, @fields) = @w;
    $ops{$mnemonic} = [map { [split /:/, $_, 2] } @fields];
}
close $t;

my $probe_location = '@9999:1';
my $compiler_id = do {
    open my $binary, '<', $compiler or die "$compiler: $!\n";
    binmode $binary;
    Digest::MD5->new->addfile($binary)->hexdigest;
};
our $current;
my $checks = 0;
my (%seen, @violations, %cache);
my $store = "$work/observations";
if (open my $saved, '<', $store) {
    while (<$saved>) { chomp; my ($key, $state) = split /\t/; $cache{$key} = $state; }
    close $saved;
}

sub state_of {
    my ($lines, $at, $local) = @_;
    my $key = "$compiler_id:$current:$at:$local";
    return $cache{$key} if exists $cache{$key};
    my @variant = @$lines;
    splice @variant, $at, 0, "$probe_location drop $local\n";
    my $file = "$work/probe.lkjir";
    open my $out, '>', $file or die "$file: $!\n";
    print $out @variant;
    close $out;
    $checks++;
    my $diagnostic = `"$compiler" check "$file" --no-store 2>&1`;
    my $state = 'live';
    for my $row (split /\n/, $diagnostic) {
        next unless $row =~ /^\S+?:(\d+):(\d+): (E_[A-Z_]+)/;
        # Bare `@LINE` locations report the IR text line instead.
        if ("$1:$2" eq '9999:1' || "$1:$2" eq ($at + 1) . ':1') {
            $state = $3 eq 'E_BORROW' ? 'loaned' : $3 eq 'E_MOVE' ? 'dead' : "refused-$3";
        } elsif ($3 ne 'E_MOVE' && $3 ne 'E_BORROW') {
            $state = "unexpected-$3";
        }
        last;
    }
    return $cache{$key} = $state;
}

sub judge {
    my ($role, $flags, $before, $after, $mnemonic, $projected) = @_;
    return 0 if "$before $after" =~ /unexpected/;
    return $before eq 'dead' && $after eq 'live' if $role eq 'def';
    return $after eq 'dead' if $role eq 'use' || $role eq 'uses';
    if ($role =~ /^place-move-(.+)$/) {
        return $after eq 'dead' if $flags->{$1};
        $role = 'observe';
    }
    return $before eq $after && $after ne 'dead' if $role eq 'observe' || $role eq 'place-observe';
    return $after ne 'dead' && ($projected || $after eq 'loaned') if $role eq 'place-loan';
    if ($role eq 'place-write') {
        return $after ne 'loaned' if $projected;
        return $before ne 'dead' && $after eq 'dead' if $mnemonic eq 'drop';
        return $after eq 'dead' if $mnemonic eq 'drop-if';
        return $after eq 'live' if $mnemonic eq 'assign';
        return $before ne 'dead' && $after eq 'live';
    }
    die "unknown role $role\n";
}

for my $ir (@rest) {
    open my $in, '<', $ir or die "$ir: $!\n";
    my @lines = <$in>;
    close $in;
    $current = $ir;
    # Structured reachability: a probe at a dead point always passes, so
    # instructions there are not judged. Frames are [kind, entry, then, exits].
    my ($live, @frames) = (1);
    for my $index (0 .. $#lines) {
        unless ($lines[$index] =~ /^@\S+ (\S.*)$/) { ($live, @frames) = (1); next; }
        my ($mnemonic, @words) = split ' ', $1;
        my $here = $live;
        if ($mnemonic eq 'loop') { push @frames, ['loop', $live, 0, 0]; next; }
        if ($mnemonic eq 'else') { $frames[-1][2] = $live; $live = $frames[-1][1]; $frames[-1][0] = 'else'; next; }
        if ($mnemonic eq 'end') {
            my $frame = pop @frames;
            $live = $frame->[0] eq 'loop' ? $frame->[3] : $frame->[0] eq 'else' ? ($frame->[2] || $live) : $frame->[1];
            next;
        }
        if ($mnemonic eq 'break' || $mnemonic eq 'break-to') {
            my $depth = $mnemonic eq 'break' ? 0 : $words[0];
            my @loops = grep { $_->[0] eq 'loop' } reverse @frames;
            $loops[$depth][3] ||= $live if $loops[$depth];
        }
        if ($skip{$mnemonic}) { $live = 0; next; }
        if ($mnemonic eq 'if') { push @frames, ['if', $live, 0, 0]; }
        next unless $here;
        my $fields = $ops{$mnemonic} or do {
            push @violations, "$ir:" . ($index + 1) . ": $mnemonic has no table row";
            next;
        };
        # One word per field; a trailing place or operand list takes the rest.
        my (%flags, @slots);
        for my $f (0 .. $#$fields) {
            my ($name, $role) = @{$fields->[$f]};
            my $last = $f == $#$fields;
            if ($role eq 'uses') {
                my @list = $last ? splice(@words, 0) : (shift @words);
                push @slots, map { [$name, $role, $_] } @list;
            } elsif ($role =~ /^place-/) {
                my @place = $last ? splice(@words, 0) : (shift @words);
                push @slots, [$name, $role, $place[0], @place > 1];
            } elsif ($role =~ /^flag-([^-]+)-/) {
                $flags{$name} = (shift @words) eq $1;
            } elsif ($role eq 'imm') {
                shift @words;
            } else {
                push @slots, [$name, $role, shift @words];
            }
        }
        my %count;
        $count{$_->[2]}++ for grep { defined $_->[2] } @slots;
        for my $slot (@slots) {
            my ($name, $role, $local, $projected) = @$slot;
            # The probe drops the whole local, so a projected move is a partial
            # move it cannot see; judge it as a write.
            $role = 'place-write' if $projected && $role =~ /^place-move-(.+)$/ && $flags{$1};
            next unless defined $local && $local =~ /^\d+$/ && $count{$local} == 1;
            my $after = state_of(\@lines, $index + 1, $local);
            my $before = $role =~ /^(use|uses|place-loan)$/ ||
                ($role =~ /^place-move-(.+)$/ && $flags{$1})
                ? '-' : state_of(\@lines, $index, $local);
            $seen{$mnemonic}++;
            $seen{"$mnemonic:$name"}++;
            next if judge($role, \%flags, $before, $after, $mnemonic, $projected);
            push @violations, sprintf "%s:%d: %s %s:%s local %s observed %s -> %s",
                $ir, $index + 1, $mnemonic, $name, $role, $local, $before, $after;
        }
    }
}
for my $mnemonic (sort keys %required) {
    push @violations, "required " . ($mnemonic =~ /:/ ? 'field' : 'mnemonic') . " $mnemonic was not observed" unless $seen{$mnemonic};
}
open my $saved, '>', $store or die "$store: $!\n";
print $saved map { "$_\t$cache{$_}\n" } sort keys %cache;
close $saved;
print STDERR "$_\n" for @violations;
printf "%s ir-effects roles: %d operand observations, %d checker runs, mnemonics %s\n",
    @violations ? 'refused' : 'ok', (eval { my $n = 0; $n += $seen{$_} for grep { !/:/ } keys %seen; $n }), $checks,
    join ' ', map { "$_:$seen{$_}" } grep { !/:/ } sort keys %seen;
printf "fields observed: %s\n", join ' ', grep { /:/ } sort keys %seen;
exit(@violations ? 1 : 0);
