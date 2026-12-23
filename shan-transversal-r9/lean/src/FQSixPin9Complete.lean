import FQSixPin9C2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin9
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 700) : False := by
  have eq : db 901= ⟨0,0⟩ := by decide +kernel
  have e := p902 h 901 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin9
