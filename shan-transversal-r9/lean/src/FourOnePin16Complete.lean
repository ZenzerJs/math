import FourOnePin16C9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin16
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1125) : False := by
  have eq : db 2012= ⟨0,0⟩ := by decide +kernel
  have e := p2013 h 2012 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin16
