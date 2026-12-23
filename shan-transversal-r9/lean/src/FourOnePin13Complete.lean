import FourOnePin13C13

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin13
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1285) : False := by
  have eq : db 2556= ⟨0,0⟩ := by decide +kernel
  have e := p2557 h 2556 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin13
