import FQPencilPin2C11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin2
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1220) : False := by
  have eq : db 2472= ⟨0,0⟩ := by decide +kernel
  have e := p2473 h 2472 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQPencilPin2
