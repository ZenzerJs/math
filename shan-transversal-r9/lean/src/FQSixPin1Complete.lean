import FQSixPin1C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 466) : False := by
  have eq : db 599= ⟨0,0⟩ := by decide +kernel
  have e := p600 h 599 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin1
