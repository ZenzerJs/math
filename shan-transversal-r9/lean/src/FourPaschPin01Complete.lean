import FourPaschPin01C4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourPaschPin01
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 730) : False := by
  have eq : db 978= ⟨0,0⟩ := by decide +kernel
  have e := p979 h 978 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourPaschPin01
