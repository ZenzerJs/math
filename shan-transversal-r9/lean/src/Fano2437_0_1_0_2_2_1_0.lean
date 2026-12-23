import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_1_0_2_2_1_0_0
import Fano2437_0_1_0_2_2_1_0_1
import Fano2437_0_1_0_2_2_1_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_2_2_1_0 : CutState := ⟨13,[6145,8708,4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041]),(false,[161,1057]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[2144])],1,10⟩
theorem w2437_kids_0_1_0_2_2_1_0 : frontier 4 1 w2437_state_0_1_0_2_2_1_0 = [w2437_state_0_1_0_2_2_1_0_0,w2437_state_0_1_0_2_2_1_0_1,w2437_state_0_1_0_2_2_1_0_2] := by decide +kernel
theorem w2437_closed_0_1_0_2_2_1_0 : cutEval 4 w2437_state_0_1_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_1_0_2_2_1_0]
  simp [w2437_closed_0_1_0_2_2_1_0_0,w2437_closed_0_1_0_2_2_1_0_1,w2437_closed_0_1_0_2_2_1_0_2]
#print axioms w2437_closed_0_1_0_2_2_1_0
end ShanDenseSearch
