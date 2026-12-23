import FQSixPin3C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin3
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 492) : False := by
  have eq : db 644= ⟨0,0⟩ := by decide +kernel
  have e := p645 h 644 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin3
