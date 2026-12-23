import FourOnePin10C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin10
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1128) : False := by
  have eq : db 1857= ⟨0,0⟩ := by decide +kernel
  have e := p1858 h 1857 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin10
