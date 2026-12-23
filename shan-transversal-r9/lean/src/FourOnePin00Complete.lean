import FourOnePin00C6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin00
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 975) : False := by
  have eq : db 1316= ⟨0,0⟩ := by decide +kernel
  have e := p1317 h 1316 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin00
