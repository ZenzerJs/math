import FQSixPin7C5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 928) : False := by
  have eq : db 1356= ⟨0,0⟩ := by decide +kernel
  have e := p1357 h 1356 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin7
