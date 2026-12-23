import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_3_1_4_0_0 : CutState := ⟨12,[10244,6145,9248,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1041]),(false,[161,545]),(false,[138,1034,8202]),(false,[8210]),(false,[]),(false,[]),(false,[140,268,1036]),(false,[276]),(false,[4132]),(false,[324]),(false,[1104]),(false,[608,2144,4192])],0,10⟩
theorem w2437_empty_6_1_0_3_1_4_0_0 : frontier 4 2 w2437_state_6_1_0_3_1_4_0_0 = [] := by decide +kernel
theorem w2437_closed_6_1_0_3_1_4_0_0 : cutEval 4 w2437_state_6_1_0_3_1_4_0_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_6_1_0_3_1_4_0_0]
  rfl
#print axioms w2437_closed_6_1_0_3_1_4_0_0
end ShanDenseSearch
