import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl0 : List (List Mask × (Nat × Nat)) := [([2304, 8448, 1536, 2560, 4608, 8704],(3,2)),([2304, 8448, 1536, 2560, 4608, 9216],(5,3)),([2304, 8448, 1536, 2560, 4608, 6144],(5,0)),([2304, 8448, 1536, 2560, 4608, 10240],(5,4)),([2304, 8448, 1536, 2560, 8704, 9216],(5,8)),([2304, 8448, 1536, 2560, 8704, 6144],(4,7)),([2304, 8448, 1536, 2560, 8704, 10240],(5,9)),([2304, 8448, 1536, 2560, 9216, 6144],(4,3)),([2304, 8448, 1536, 2560, 9216, 10240],(4,8)),([2304, 8448, 1536, 2560, 6144, 10240],(4,5))]
theorem F12wit0 : F12tbl0.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
