import FourPaschPin07C6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin07
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 923) : False := by
  have eq : db 1494= ⟨0,0⟩ := by decide +kernel
  have e := p1495 h 1494 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin07
