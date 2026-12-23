import FourOnePin01C6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin01
open OML.MaskRUP
theorem noModel {v : Nat → Prop} (h : Prefix v db 947) : False := by
  have eq : db 1286= ⟨0,0⟩ := by decide +kernel
  have e := p1287 h 1286 (by decide)
  rw [eq] at e
  exact empty_false e
#print axioms noModel
end FourOnePin01
