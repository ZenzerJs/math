import FourOnePin03C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin03
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1150) : False := by
  have eq : db 2114= ⟨0,0⟩ := by decide +kernel
  have e := p2115 h 2114 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin03
