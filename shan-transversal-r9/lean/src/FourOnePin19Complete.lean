import FourOnePin19C7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin19
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 963) : False := by
  have eq : db 1392= ⟨0,0⟩ := by decide +kernel
  have e := p1393 h 1392 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin19
