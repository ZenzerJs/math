import FourOnePin17C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin17
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1132) : False := by
  have eq : db 2107= ⟨0,0⟩ := by decide +kernel
  have e := p2108 h 2107 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin17
