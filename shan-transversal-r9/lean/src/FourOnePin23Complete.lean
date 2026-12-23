import FourOnePin23C11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin23
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1195) : False := by
  have eq : db 2249= ⟨0,0⟩ := by decide +kernel
  have e := p2250 h 2249 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin23
