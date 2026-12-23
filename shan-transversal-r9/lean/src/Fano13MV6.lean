import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def mv6 : List Nat := [62129658854909011, 62129658854909236, 62129658854909251, 62129658855031621, 62129658855031636, 62129658855031861]
theorem move6 : mv6.all (fun p => moveOK p && fixOK fAxes p) = true := by decide +kernel
end ShanDenseSearch.Fano13
