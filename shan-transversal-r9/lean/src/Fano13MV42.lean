import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def mv42 : List Nat := [62129658858385921, 62129658858385936, 62129658859307041, 62129658859307266, 62129658859307296, 62129658859307521]
theorem move42 : mv42.all (fun p => moveOK p && fixOK fAxes p) = true := by decide +kernel
end ShanDenseSearch.Fano13
