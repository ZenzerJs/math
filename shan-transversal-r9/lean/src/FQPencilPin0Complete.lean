import FQPencilPin0C16

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin0
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1314) : False := by
  have eq : db 2912= ⟨0,0⟩ := by decide +kernel
  have e := p2913 h 2912 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQPencilPin0
