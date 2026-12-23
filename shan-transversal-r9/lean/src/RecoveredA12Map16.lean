import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def a12mv16 : List Nat := [62129658859307026, 62129658859368466]
theorem a12map16 : a12mv16.all (fun p=>moveOK p && fixOK fAxes p)=true := by decide +kernel
end ShanDenseSearch.Fano12
