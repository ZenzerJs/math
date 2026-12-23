import Fano12RecoveredBase
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
def F12tbl60 : List (List Mask × (Nat × Nat)) := [([8448, 1536, 2560, 4608, 9216, 10240],(1,12)),([8448, 1536, 2560, 4608, 6144, 10240],(3,13)),([8448, 1536, 2560, 8704, 9216, 6144],(0,13)),([8448, 1536, 2560, 8704, 9216, 10240],(1,15)),([8448, 1536, 2560, 8704, 6144, 10240],(1,16)),([8448, 1536, 2560, 9216, 6144, 10240],(0,7)),([8448, 1536, 4608, 8704, 9216, 6144],(1,0)),([8448, 1536, 4608, 8704, 9216, 10240],(1,1)),([8448, 1536, 4608, 8704, 6144, 10240],(3,7)),([8448, 1536, 4608, 9216, 6144, 10240],(0,3))]
theorem F12wit60 : F12tbl60.all (fun t=>witness fMaps FR fAxes t.1 t.2)=true := by decide +kernel
end ShanDenseSearch.Fano12
