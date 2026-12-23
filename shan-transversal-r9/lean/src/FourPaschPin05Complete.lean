import FourPaschPin05C6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin05
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 865) : False := by
  have eq : db 1217= ⟨0,0⟩ := by decide +kernel
  have e := p1218 h 1217 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin05
