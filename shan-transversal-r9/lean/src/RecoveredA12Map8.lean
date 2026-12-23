import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def a12mv8 : List Nat := [62129658853987636, 62129658855953221, 62129658855953236, 62129658855953716]
theorem a12map8 : a12mv8.all (fun p=>moveOK p && fixOK fAxes p)=true := by decide +kernel
end ShanDenseSearch.Fano12
