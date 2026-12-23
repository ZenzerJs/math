import FourOnePin18C15

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin18
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1337) : False := by
  have eq : db 2847= ⟨0,0⟩ := by decide +kernel
  have e := p2848 h 2847 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin18
