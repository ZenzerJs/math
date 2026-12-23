import FourOnePin06C4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin06
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 764) : False := by
  have eq : db 1016= ⟨0,0⟩ := by decide +kernel
  have e := p1017 h 1016 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin06
