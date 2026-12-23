import FQSixPin6C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin6
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 620) : False := by
  have eq : db 823= ⟨0,0⟩ := by decide +kernel
  have e := p824 h 823 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin6
