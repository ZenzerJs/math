import FQPencilPin3C18

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1356) : False := by
  have eq : db 2911= ⟨0,0⟩ := by decide +kernel
  have e := p2912 h 2911 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQPencilPin3
