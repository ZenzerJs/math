import FourOnePin12C4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin12
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 839) : False := by
  have eq : db 1143= ⟨0,0⟩ := by decide +kernel
  have e := p1144 h 1143 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin12
