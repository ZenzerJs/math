import FourOnePin22C7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin22
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1017) : False := by
  have eq : db 1398= ⟨0,0⟩ := by decide +kernel
  have e := p1399 h 1398 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin22
