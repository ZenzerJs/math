import Fano13OrbitBase
namespace ShanDenseSearch.Fano13
open ShanDenseSemantics
open ShanDenseSearch.Fano2423Orbit (decode validMap validMap_sound seed)
set_option maxRecDepth 14000
set_option maxHeartbeats 0
def mv18 : List Nat := [62129658856014661, 62129658856014676, 62129658856014901, 62129658856014931, 62129658856015156, 62129658856015171]
theorem move18 : mv18.all (fun p => moveOK p && fixOK fAxes p) = true := by decide +kernel
end ShanDenseSearch.Fano13
