import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl10 : List (List Mask × (Nat × Nat)) := [([2304, 8448, 1536, 4608, 8704, 9216],(3,0)),([2304, 8448, 1536, 4608, 8704, 6144],(3,3)),([2304, 8448, 1536, 4608, 8704, 10240],(3,4)),([2304, 8448, 1536, 4608, 9216, 6144],(0,10)),([2304, 8448, 1536, 4608, 9216, 10240],(3,11)),([2304, 8448, 1536, 4608, 6144, 10240],(5,11)),([2304, 8448, 1536, 8704, 9216, 6144],(2,11)),([2304, 8448, 1536, 8704, 9216, 10240],(4,14)),([2304, 8448, 1536, 8704, 6144, 10240],(4,13)),([2304, 8448, 1536, 9216, 6144, 10240],(2,0))]
theorem F12wit10 : F12tbl10.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
