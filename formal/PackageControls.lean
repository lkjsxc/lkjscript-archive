import PackageFiles

namespace PackageControls
open PackageRule PackageRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def rows (name : String) : List String := (PackageFiles.files.lookup name).getD []
private def emptyBody : Body := ⟨0,0,[],[],[]⟩
private def emptyDescriptor : Descriptor := ⟨"",⟨"",""⟩,"",0,0,0,none⟩
private def desc (index : Nat) : Descriptor :=
  ((PackageDescriptors.rows[index]?).bind descriptor).getD emptyDescriptor
private def makeTemplateDesc := desc 0
private def takeTemplateDesc := desc 1
private def makeDesc (name : String) : Descriptor :=
  { (if name == "client-i64" || name == "wrong-instruction" || ("foreign-".toList.isPrefixOf name.toList) then desc 2 else desc 4) with file := name }
private def takeDesc (name : String) : Descriptor :=
  { (if name == "client-i64" || name == "wrong-instruction" || ("foreign-".toList.isPrefixOf name.toList) then desc 3 else desc 5) with file := name }

private def makeT : Template :=
  (template (rows "template-make") makeTemplateDesc).getD ⟨⟨"",""⟩,"",0,0,emptyBody⟩
private def takeT : Template :=
  (template (rows "template-take") takeTemplateDesc).getD ⟨⟨"",""⟩,"",0,0,emptyBody⟩
private def makeI : Instance :=
  ((candidate (rows "template-make") (rows "client-i64") makeTemplateDesc (makeDesc "client-i64") "client").map
    (fun (_,_,i) => i)).getD ⟨⟨"",""⟩,"",0,0,[],emptyBody⟩
private def i64Actual : Actual := ⟨true,none,false,false,[]⟩

/-- These propositions bind the universal model to complete decoded files and
explicitly quoted API descriptors, including the type-map substitutions. -/
theorem descriptors_complete :
    PackageDescriptors.rows.length = 6 ∧
    PackageDescriptors.rows.all (fun s => (descriptor s).isSome) = true := by decide +kernel

theorem templates_checked :
    template (rows "template-make") makeTemplateDesc = some makeT ∧
    template (rows "template-take") takeTemplateDesc = some takeT ∧
    abstractRows makeT = true ∧ abstractRows takeT = true := by decide +kernel

theorem decoded_make_instance :
    candidate (rows "template-make") (rows "client-i64") makeTemplateDesc
      (makeDesc "client-i64") "client" = some (makeT,i64Actual,makeI) := by decide +kernel

private def certificate : Certificate :=
  ⟨makeT,i64Actual,makeI,by decide +kernel,by decide +kernel⟩

theorem i64_item_copy_drop_admitted :
    ["client-i64","client-item","client-copy","client-drop"].all (fun name =>
      admitted (rows "template-make") (rows name) makeTemplateDesc (makeDesc name) "client" &&
      admitted (rows "template-take") (rows name) takeTemplateDesc (takeDesc name) "client") = true := by decide +kernel

theorem third_unit_admitted :
    admitted (rows "template-make") (rows "client-i64") makeTemplateDesc (makeDesc "client-i64") "third" = true := by decide +kernel

theorem reexport_original :
    (reexport certificate "facade").candidate.brand = ⟨"owner","Vault"⟩ := by decide +kernel

theorem owner_frame_only (member : row ∈ certificate.candidate.body.rows)
    (access : row.op.access = some brand) : brand.principal = "owner" := by
  exact certified_access certificate member access

theorem changed_instruction_decodes :
    (candidate (rows "template-make-edited") (rows "wrong-instruction") makeTemplateDesc (makeDesc "wrong-instruction") "client").isSome = true := by decide +kernel

theorem changed_instruction_refused :
    admitted (rows "template-make-edited") (rows "wrong-instruction") makeTemplateDesc (makeDesc "wrong-instruction") "client" = false := by decide +kernel

/-- A same-shaped extra scalar declaration is not a canonical primitive slot. -/
private def duplicatePrimitiveRows : List String :=
  (rows "client-i64").take 9 ++ ["type \"i64_duplicate\" int 64 signed"] ++
    (rows "client-i64").drop 9

theorem noncanonical_primitive_refused :
    (program duplicatePrimitiveRows).isSome = true ∧
    (candidate (rows "template-make") duplicatePrimitiveRows makeTemplateDesc
      {(makeDesc "client-i64") with mapping := some [0,1,2,8,4,5,6,3,7]} "client").isNone = true := by
  decide +kernel

theorem forged_family_refused :
    admitted (rows "template-make") (rows "client-i64") makeTemplateDesc
      {(makeDesc "client-i64") with brand := ⟨"owner","OtherVault"⟩} "client" = false := by decide +kernel

theorem forged_owner_refused :
    admitted (rows "template-make") (rows "client-i64") makeTemplateDesc
      {(makeDesc "client-i64") with brand := ⟨"client","Vault"⟩} "client" = false := by decide +kernel

theorem consumer_calls_allowed :
    clientAdmitted (rows "client-i64") (makeDesc "client-i64") 2 "client" = true := by decide +kernel

theorem foreign_access_refused :
    ["foreign-construct","foreign-project","foreign-match"].all (fun name =>
      (client (rows name) (makeDesc name) 2).isSome &&
      !clientAdmitted (rows name) (makeDesc name) 2 "client") = true := by decide +kernel

/-- Both templates carry one opaque token; take cleans only its moved shell. -/
theorem decoded_make_actions :
    actions makeT.body.rows = some [.move 0 1,.wrap 1 2,.ret 2 .wrapped] := by decide +kernel

theorem decoded_take_actions :
    actions takeT.body.rows = some [.unwrap 0 1,.dispose 0 false,.ret 1 .payload] := by decide +kernel

theorem decoded_make_run :
    run (entry .payload) [.move 0 1,.wrap 1 2,.ret 2 .wrapped] =
      some ⟨none,.wrapped,[],true,0⟩ := by decide +kernel

theorem decoded_take_run :
    run (entry .wrapped) [.unwrap 0 1,.dispose 0 false,.ret 1 .payload] =
      some ⟨none,.payload,[],true,0⟩ := by decide +kernel

theorem make_ownership_preserved :
    (State.mk none .wrapped [] true 0).carrier = none ∧
    (State.mk none .wrapped [] true 0).destroyed = 0 :=
  normal_return_preserves_payload decoded_make_run rfl

theorem take_ownership_preserved :
    (State.mk none .payload [] true 0).carrier = none ∧
    (State.mk none .payload [] true 0).destroyed = 0 :=
  normal_return_preserves_payload decoded_take_run rfl

theorem duplicate_abstract_parameter_refused :
    (template (rows "template-double") makeTemplateDesc).isNone = true := by decide +kernel

private def doubled : Template :=
  ((program (rows "template-double")).bind (fun p =>
    (body p 0 7 8 ⟨"owner","Vault"⟩ true).map (fun b => {makeT with body := b}))).getD makeT

theorem duplicate_refusal_is_ownership :
    (program (rows "template-double")).isSome = true ∧
    abstractRows doubled = true ∧ flow doubled = none := by decide +kernel

private def dropActual : Actual :=
  ((program (rows "client-drop")).bind (fun p => actual p "client" 7)).getD ⟨false,none,false,false,[]⟩
private def copyActual : Actual :=
  ((program (rows "client-copy")).bind (fun p => actual p "client" 7)).getD ⟨false,none,false,false,[]⟩

theorem client_destructor_bound :
    dropActual.owned = true ∧ dropActual.copy = false ∧
    cleanupTarget dropActual true = some "client/7/3/Item::drop" ∧
    cleanupTarget dropActual false = none := by decide +kernel

theorem client_copy_contract :
    copyActual.owned = true ∧ copyActual.copy = true ∧ copyActual.drop = none := by decide +kernel

theorem caller_drop_once :
    run (entry .payload) [.dispose 0 false] = some ⟨none,.payload,[],false,1⟩ ∧
    run (entry .payload) [.dispose 0 false,.dispose 0 false] = none := by decide +kernel

private def ordinary : Body :=
  (client (rows "client-i64") (makeDesc "client-i64") 2).getD emptyBody

theorem decoded_client_has_no_owner_access (member : row ∈ ordinary.rows)
    (access : row.op.access = some brand) (foreign : brand.principal ≠ "client") : False :=
  client_no_privilege (by decide +kernel : clientBodyOK "client" ordinary.rows = true) member access foreign

private def editedT : Template :=
  (template (rows "template-make-edited") makeTemplateDesc).getD ⟨⟨"",""⟩,"",0,0,emptyBody⟩
private def editedI : Instance :=
  ((candidate (rows "template-make-edited") (rows "client-i64-edited") makeTemplateDesc (makeDesc "client-i64") "client").map
    (fun (_,_,i) => i)).getD ⟨⟨"",""⟩,"",0,0,[],emptyBody⟩
private def editedCertificate : Certificate :=
  ⟨editedT,i64Actual,editedI,by decide +kernel,by decide +kernel⟩

theorem private_edit_admitted :
    admitted (rows "template-make-edited") (rows "client-i64-edited") makeTemplateDesc
      (makeDesc "client-i64") "client" = true := by decide +kernel

theorem stale_instance_refused :
    admitted (rows "template-make-edited") (rows "client-i64") makeTemplateDesc
      (makeDesc "client-i64") "client" = false := by decide +kernel

theorem private_edit_changes_code :
    certificate.candidate.body.rows ≠ editedCertificate.candidate.body.rows := by decide +kernel

theorem decoded_cleanup_bounds :
    makeT.cleanupBound = false ∧ editedT.cleanupBound = false ∧
    takeT.cleanupBound = true := by decide +kernel

theorem private_edit_preserves_exposure :
    expose certificate = expose editedCertificate := by decide +kernel

theorem reused_semantic_judgment (judgment : Exposure → Prop) :
    judgment (expose certificate) ↔ judgment (expose editedCertificate) :=
  exposure_reuse certificate editedCertificate private_edit_preserves_exposure judgment

private def makeAdmission : Admission :=
  ⟨certificate,.payload,[.move 0 1,.wrap 1 2,.ret 2 .wrapped],
    ⟨none,.wrapped,[],true,0⟩,by decide +kernel,decoded_make_actions,decoded_make_run,rfl⟩

private def editedAdmission : Admission :=
  ⟨editedCertificate,.payload,[.nop,.nop,.move 0 1,.wrap 1 2,.ret 2 .wrapped],
    ⟨none,.wrapped,[],true,0⟩,by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩

/-- Template checking and concrete correspondence jointly establish both the
frame boundary and transfer of the same single opaque payload account. -/
theorem decoded_package_judgment :
    (∀ r ∈ makeAdmission.certificate.candidate.body.rows, ∀ b,
      r.op.access = some b → b.principal = makeAdmission.certificate.principal) ∧
    actions makeAdmission.certificate.candidate.body.rows = some makeAdmission.code ∧
    makeAdmission.result.carrier = none ∧ makeAdmission.result.destroyed = 0 :=
  admitted_package_sound makeAdmission

theorem edited_package_judgment :
    (∀ r ∈ editedAdmission.certificate.candidate.body.rows, ∀ b,
      r.op.access = some b → b.principal = editedAdmission.certificate.principal) ∧
    actions editedAdmission.certificate.candidate.body.rows = some editedAdmission.code ∧
    editedAdmission.result.carrier = none ∧ editedAdmission.result.destroyed = 0 :=
  admitted_package_sound editedAdmission

#print axioms decoded_package_judgment
#print axioms edited_package_judgment
#print axioms descriptors_complete
#print axioms templates_checked
#print axioms decoded_make_instance
#print axioms i64_item_copy_drop_admitted
#print axioms third_unit_admitted
#print axioms reexport_original
#print axioms owner_frame_only
#print axioms changed_instruction_decodes
#print axioms changed_instruction_refused
#print axioms noncanonical_primitive_refused
#print axioms forged_family_refused
#print axioms forged_owner_refused
#print axioms foreign_access_refused
#print axioms decoded_make_actions
#print axioms decoded_take_actions
#print axioms make_ownership_preserved
#print axioms take_ownership_preserved
#print axioms duplicate_refusal_is_ownership
#print axioms duplicate_abstract_parameter_refused
#print axioms client_destructor_bound
#print axioms client_copy_contract
#print axioms caller_drop_once
#print axioms decoded_client_has_no_owner_access
#print axioms private_edit_admitted
#print axioms stale_instance_refused
#print axioms private_edit_changes_code
#print axioms decoded_cleanup_bounds
#print axioms private_edit_preserves_exposure
#print axioms reused_semantic_judgment
end PackageControls
