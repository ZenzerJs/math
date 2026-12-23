import FQPencilPin4C25

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1450) : False := by
  have eq : db 3725= ⟨0,0⟩ := by decide +kernel
  have e := p3726 h 3725 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQPencilPin4
