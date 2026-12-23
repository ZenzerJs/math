import FQSixPin2C2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 762) : False := by
  have eq : db 1008= ⟨0,0⟩ := by decide +kernel
  have e := p1009 h 1008 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin2
