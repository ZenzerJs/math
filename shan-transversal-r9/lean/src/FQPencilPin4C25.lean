import FQPencilPin4C24

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open OML.MaskRUP
private def b3725 : Array (Nat × Nat) := #[(12,0x2aa4000039accc003a28bc003a10b4003a1c720039a0820039e070003a2cba0039d86e003a1874003a24be003a30b8)]
private theorem ok3725 : batch db 3725 b3725 = true := by decide +kernel
theorem p3726 {v : Nat → Prop} (h : Prefix v db 1450) : Prefix v db 3726 := extend (p3725 h) ok3725
end FQPencilPin4
