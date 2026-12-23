import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def a12mv12 : List Nat := [62129658857279506, 62129658857340946, 62129658858262546, 62129658858385426]
theorem a12map12 : a12mv12.all (fun p=>moveOK p && fixOK fAxes p)=true := by decide +kernel
end ShanDenseSearch.Fano12
