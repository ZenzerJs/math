import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl40 : List (List Mask × (Nat × Nat)) := [([2304, 1536, 2560, 4608, 6144, 10240],(4,1)),([2304, 1536, 2560, 8704, 9216, 6144],(4,4)),([2304, 1536, 2560, 8704, 9216, 10240],(4,9)),([2304, 1536, 2560, 8704, 6144, 10240],(4,6)),([2304, 1536, 2560, 9216, 6144, 10240],(2,2)),([2304, 1536, 4608, 8704, 9216, 6144],(4,11)),([2304, 1536, 4608, 8704, 9216, 10240],(5,13)),([2304, 1536, 4608, 8704, 6144, 10240],(4,12)),([2304, 1536, 4608, 9216, 6144, 10240],(2,3)),([2304, 1536, 8704, 9216, 6144, 10240],(2,4))]
theorem F12wit40 : F12tbl40.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
