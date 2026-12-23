import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def a12mv0 : List Nat := [62129658853925701, 62129658853925716, 62129658853925941, 62129658853925971]
theorem a12map0 : a12mv0.all (fun p=>moveOK p && fixOK fAxes p)=true := by decide +kernel
end ShanDenseSearch.Fano12
