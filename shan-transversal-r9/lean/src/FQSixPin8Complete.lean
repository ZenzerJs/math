import FQSixPin8C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 478) : False := by
  have eq : db 629= ⟨0,0⟩ := by decide +kernel
  have e := p630 h 629 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin8
