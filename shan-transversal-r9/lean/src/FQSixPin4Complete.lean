import FQSixPin4C2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 671) : False := by
  have eq : db 885= ⟨0,0⟩ := by decide +kernel
  have e := p886 h 885 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin4
