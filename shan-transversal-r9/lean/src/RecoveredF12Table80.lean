import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl80 : List (List Mask × (Nat × Nat)) := [([1536, 2560, 4608, 9216, 6144, 10240],(2,8)),([1536, 2560, 8704, 9216, 6144, 10240],(2,9)),([1536, 4608, 8704, 9216, 6144, 10240],(0,8)),([2560, 4608, 8704, 9216, 6144, 10240],(0,9))]
theorem F12wit80 : F12tbl80.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
