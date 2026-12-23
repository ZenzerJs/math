import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl20 : List (List Mask × (Nat × Nat)) := [([2304, 8448, 2560, 4608, 8704, 9216],(1,7)),([2304, 8448, 2560, 4608, 8704, 6144],(3,8)),([2304, 8448, 2560, 4608, 8704, 10240],(3,9)),([2304, 8448, 2560, 4608, 9216, 6144],(0,11)),([2304, 8448, 2560, 4608, 9216, 10240],(1,13)),([2304, 8448, 2560, 4608, 6144, 10240],(1,14)),([2304, 8448, 2560, 8704, 9216, 6144],(0,12)),([2304, 8448, 2560, 8704, 9216, 10240],(0,15)),([2304, 8448, 2560, 8704, 6144, 10240],(2,15)),([2304, 8448, 2560, 9216, 6144, 10240],(2,1))]
theorem F12wit20 : F12tbl20.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
