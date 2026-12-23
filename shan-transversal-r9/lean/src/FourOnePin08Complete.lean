import FourOnePin08C16

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin08
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 1371) : False := by
  have eq : db 2798= ⟨0,0⟩ := by decide +kernel
  have e := p2799 h 2798 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin08
