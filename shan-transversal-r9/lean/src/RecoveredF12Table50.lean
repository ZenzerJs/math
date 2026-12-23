import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl50 : List (List Mask × (Nat × Nat)) := [([2304, 2560, 4608, 8704, 9216, 6144],(2,13)),([2304, 2560, 4608, 8704, 9216, 10240],(0,16)),([2304, 2560, 4608, 8704, 6144, 10240],(4,15)),([2304, 2560, 4608, 9216, 6144, 10240],(2,5)),([2304, 2560, 8704, 9216, 6144, 10240],(2,6)),([2304, 4608, 8704, 9216, 6144, 10240],(2,7)),([8448, 1536, 2560, 4608, 8704, 9216],(3,1)),([8448, 1536, 2560, 4608, 8704, 6144],(3,5)),([8448, 1536, 2560, 4608, 8704, 10240],(3,6)),([8448, 1536, 2560, 4608, 9216, 6144],(1,11))]
theorem F12wit50 : F12tbl50.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
