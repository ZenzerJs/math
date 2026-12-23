import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl30 : List (List Mask × (Nat × Nat)) := [([2304, 8448, 4608, 8704, 9216, 6144],(1,3)),([2304, 8448, 4608, 8704, 9216, 10240],(1,5)),([2304, 8448, 4608, 8704, 6144, 10240],(1,8)),([2304, 8448, 4608, 9216, 6144, 10240],(0,0)),([2304, 8448, 8704, 9216, 6144, 10240],(0,1)),([2304, 1536, 2560, 4608, 8704, 9216],(5,5)),([2304, 1536, 2560, 4608, 8704, 6144],(5,1)),([2304, 1536, 2560, 4608, 8704, 10240],(5,6)),([2304, 1536, 2560, 4608, 9216, 6144],(4,0)),([2304, 1536, 2560, 4608, 9216, 10240],(5,7))]
theorem F12wit30 : F12tbl30.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
