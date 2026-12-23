import FourOnePin09C9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin09
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1149) : False := by
  have eq : db 1836= ⟨0,0⟩ := by decide +kernel
  have e := p1837 h 1836 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin09
