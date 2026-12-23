import FourOnePin11C14

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin11
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1279) : False := by
  have eq : db 2500= ⟨0,0⟩ := by decide +kernel
  have e := p2501 h 2500 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin11
