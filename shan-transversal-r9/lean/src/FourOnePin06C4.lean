import FourOnePin06C3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FourOnePin06
open OML.MaskRUP
private def b1012 : Array (Nat × Nat) := #[(2,0x3fc00000fcd01),(2,0x43800000fcd01),(9,0x5000000c5092000fbc66000fb06c000fac70000f9c72000fa86a000c3468000fd06e),(9,0x5400000c8cdc000fc4b2000f90b4000c74ba000fc8b0000f98bc000fb4b6000fd4b8),(3,0x3e000000fdccb000fd881)]
private theorem ok1012 : batch db 1012 b1012 = true := by decide +kernel
theorem p1017 {v : Nat → Prop} (h : Prefix v db 764) : Prefix v db 1017 := extend (p1012 h) ok1012
end FourOnePin06
