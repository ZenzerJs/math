import FourOnePin05C12

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin05
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1238) : False := by
  have eq : db 2254= ⟨0,0⟩ := by decide +kernel
  have e := p2255 h 2254 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin05
