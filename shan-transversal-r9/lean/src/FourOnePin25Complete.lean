import FourOnePin25C8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin25
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1060) : False := by
  have eq : db 1643= ⟨0,0⟩ := by decide +kernel
  have e := p1644 h 1643 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin25
