import FourPaschPin06C9

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin06
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 974) : False := by
  have eq : db 1764= ⟨0,0⟩ := by decide +kernel
  have e := p1765 h 1764 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin06
