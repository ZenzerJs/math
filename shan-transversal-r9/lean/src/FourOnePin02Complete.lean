import FourOnePin02C7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin02
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 998) : False := by
  have eq : db 1368= ⟨0,0⟩ := by decide +kernel
  have e := p1369 h 1368 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin02
