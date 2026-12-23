import FourOnePin21C12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin21
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1179) : False := by
  have eq : db 2184= ⟨0,0⟩ := by decide +kernel
  have e := p2185 h 2184 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin21
