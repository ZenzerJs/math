import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def a12mv4 : List Nat := [62129658853926196, 62129658853926211, 62129658853987141, 62129658853987156]
theorem a12map4 : a12mv4.all (fun p=>moveOK p && fixOK fAxes p)=true := by decide +kernel
end ShanDenseSearch.Fano12
