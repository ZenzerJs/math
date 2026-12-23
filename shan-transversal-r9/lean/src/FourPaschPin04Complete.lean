import FourPaschPin04C4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin04
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 739) : False := by
  have eq : db 995= ⟨0,0⟩ := by decide +kernel
  have e := p996 h 995 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin04
