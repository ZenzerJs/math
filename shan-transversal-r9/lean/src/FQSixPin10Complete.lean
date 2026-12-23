import FQSixPin10C2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 795) : False := by
  have eq : db 1046= ⟨0,0⟩ := by decide +kernel
  have e := p1047 h 1046 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin10
