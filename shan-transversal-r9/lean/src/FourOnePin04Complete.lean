import FourOnePin04C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin04
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1171) : False := by
  have eq : db 2010= ⟨0,0⟩ := by decide +kernel
  have e := p2011 h 2010 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin04
