import FQSixPin5C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 607) : False := by
  have eq : db 783= ⟨0,0⟩ := by decide +kernel
  have e := p784 h 783 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin5
