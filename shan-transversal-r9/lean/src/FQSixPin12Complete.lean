import FQSixPin12C1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin12
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 717) : False := by
  have eq : db 890= ⟨0,0⟩ := by decide +kernel
  have e := p891 h 890 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FQSixPin12
