import FourPaschPin03C3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin03
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 656) : False := by
  have eq : db 857= ⟨0,0⟩ := by decide +kernel
  have e := p858 h 857 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin03
