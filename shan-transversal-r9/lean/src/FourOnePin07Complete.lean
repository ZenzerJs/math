import FourOnePin07C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin07
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1148) : False := by
  have eq : db 2078= ⟨0,0⟩ := by decide +kernel
  have e := p2079 h 2078 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin07
