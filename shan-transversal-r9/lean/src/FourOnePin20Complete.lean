import FourOnePin20C10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin20
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1140) : False := by
  have eq : db 2114= ⟨0,0⟩ := by decide +kernel
  have e := p2115 h 2114 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin20
