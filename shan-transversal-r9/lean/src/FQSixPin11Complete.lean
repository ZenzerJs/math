import FQSixPin11C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 456) : False := by
  have eq : db 584= ⟨0,0⟩ := by decide +kernel
  have e := p585 h 584 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin11
