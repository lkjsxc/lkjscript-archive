import EvenOwner
import Honest
import Foreign
import Delivery
import Discharge
import Extract
import Vault
import Choices
import NestedRead
import NestedBorrow
import NestedWhole
import NestedImage
import BoundOwner
import BoundClient
import DynOwner
import DynClient
import ChoiceOwner
import ChoiceTag
import ChoiceBuild
import ChoiceTest
import ChoiceIntrinsic
open UnitSealRows
namespace UnitSealControls
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem honestPair :
    checked "even" "client" EvenOwner.rows Honest.rows = true ∧
    verdict "even" "client" EvenOwner.rows Honest.rows = .admitted := by decide +kernel
theorem evenRow :
    checked "even" "client" EvenOwner.rows Foreign.rows = false ∧
    verdict "even" "client" EvenOwner.rows Foreign.rows =
      .denied ⟨3,1,"@12:11"⟩ ⟨.construct,7⟩ ⟨"even",7⟩ := by decide +kernel
theorem completed :
    checked "obligation" "client" Delivery.rows Discharge.rows = true ∧
    verdict "obligation" "client" Delivery.rows Discharge.rows = .admitted := by decide +kernel
theorem extraction :
    checked "obligation" "client" Delivery.rows Extract.rows = false ∧
    verdict "obligation" "client" Delivery.rows Extract.rows =
      .denied ⟨2,1,"@21:2"⟩ ⟨.destructure,8⟩ ⟨"obligation",8⟩ := by decide +kernel
theorem noSelfImport :
    verdict "even" "even" EvenOwner.rows Honest.rows = .malformed := by decide +kernel

private def result (p : String) (owner client : List String) (expect : Verdict) : Bool :=
  checked p "client" owner client == (expect == .admitted) &&
    verdict p "client" owner client == expect

theorem nested :
    result "vault" Vault.rows NestedWhole.rows .admitted &&
    result "vault" Vault.rows NestedRead.rows (.denied ⟨2,2,"@32"⟩ ⟨.project,7⟩ ⟨"vault",7⟩) &&
    result "vault" Vault.rows NestedBorrow.rows (.denied ⟨2,2,"@35"⟩ ⟨.borrow,7⟩ ⟨"vault",7⟩) &&
    result "vault" Vault.rows NestedImage.rows (.denied ⟨2,0,"@40"⟩ ⟨.initialize,7⟩ ⟨"vault",7⟩) := by
  decide +kernel

theorem boundCalls :
    result "vault" Vault.rows BoundOwner.rows .admitted &&
    result "vault" Vault.rows BoundClient.rows (.denied ⟨2,0,"@61"⟩ ⟨.project,7⟩ ⟨"vault",7⟩) &&
    result "vault" Vault.rows DynOwner.rows .admitted &&
    result "vault" Vault.rows DynClient.rows (.denied ⟨2,0,"@61"⟩ ⟨.project,7⟩ ⟨"vault",7⟩) := by
  decide +kernel

theorem choice :
    result "choices" Choices.rows ChoiceOwner.rows .admitted &&
    result "choices" Choices.rows ChoiceBuild.rows (.denied ⟨2,0,"@85"⟩ ⟨.construct,9⟩ ⟨"choices",9⟩) &&
    result "choices" Choices.rows ChoiceTag.rows (.denied ⟨2,1,"@89"⟩ ⟨.matchTag,9⟩ ⟨"choices",9⟩) &&
    result "choices" Choices.rows ChoiceTest.rows (.denied ⟨2,2,"@93"⟩ ⟨.matchTag,9⟩ ⟨"choices",9⟩) &&
    result "choices" Choices.rows ChoiceIntrinsic.rows (.denied ⟨2,1,"@99"⟩ ⟨.intrinsic,9⟩ ⟨"choices",9⟩) := by
  decide +kernel

#print axioms honestPair
#print axioms evenRow
#print axioms completed
#print axioms extraction
#print axioms noSelfImport
#print axioms nested
#print axioms boundCalls
#print axioms choice
end UnitSealControls
