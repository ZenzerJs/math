import FiveSortedC135

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 10130) : False := by
  have eq : db 32773= ⟨0,0⟩ := by decide +kernel
  have e := p32774 h 32773 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FiveSorted
