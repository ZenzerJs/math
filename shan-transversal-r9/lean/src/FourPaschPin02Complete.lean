import FourPaschPin02C3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin02
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 688) : False := by
  have eq : db 895= ⟨0,0⟩ := by decide +kernel
  have e := p896 h 895 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin02
