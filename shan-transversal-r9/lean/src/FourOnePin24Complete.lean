import FourOnePin24C9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin24
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1044) : False := by
  have eq : db 1628= ⟨0,0⟩ := by decide +kernel
  have e := p1629 h 1628 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin24
