import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def mv48 : List Nat := [62129658859307536, 62129658859368481, 62129658859368706, 62129658859368736, 62129658859368961, 62129658859368976]
theorem move48 : mv48.all (fun p => moveOK p && fixOK fAxes p) = true := by decide +kernel
end ShanDenseSearch.Fano13
