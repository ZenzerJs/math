import FourOnePin14C7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin14
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1018) : False := by
  have eq : db 1554= ⟨0,0⟩ := by decide +kernel
  have e := p1555 h 1554 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin14
