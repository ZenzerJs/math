import FourPaschPin00C2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin00
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 570) : False := by
  have eq : db 763= ⟨0,0⟩ := by decide +kernel
  have e := p764 h 763 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin00
