import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl70 : List (List Mask × (Nat × Nat)) := [([8448, 1536, 8704, 9216, 6144, 10240],(0,5)),([8448, 2560, 4608, 8704, 9216, 6144],(1,4)),([8448, 2560, 4608, 8704, 9216, 10240],(1,6)),([8448, 2560, 4608, 8704, 6144, 10240],(1,9)),([8448, 2560, 4608, 9216, 6144, 10240],(0,4)),([8448, 2560, 8704, 9216, 6144, 10240],(0,6)),([8448, 4608, 8704, 9216, 6144, 10240],(0,2)),([1536, 2560, 4608, 8704, 9216, 6144],(0,14)),([1536, 2560, 4608, 8704, 9216, 10240],(3,15)),([1536, 2560, 4608, 8704, 6144, 10240],(5,15))]
theorem F12wit70 : F12tbl70.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
