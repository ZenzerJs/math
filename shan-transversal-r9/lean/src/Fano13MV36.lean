import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def mv36 : List Nat := [62129658858262816, 62129658858263041, 62129658858263056, 62129658858385441, 62129658858385666, 62129658858385696]
theorem move36 : mv36.all (fun p => moveOK p && fixOK fAxes p) = true := by decide +kernel
end ShanDenseSearch.Fano13
