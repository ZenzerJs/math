import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_2_2_1_0_1 : CutState := ⟨12,[10272,6145,8708,4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,1057]),(false,[138,1034,4106,8202]),(false,[]),(false,[1058]),(false,[]),(false,[140,268,1036,4108]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_empty_0_1_0_2_2_1_0_1 : frontier 4 1 w2437_state_0_1_0_2_2_1_0_1 = [] := by decide +kernel
theorem w2437_closed_0_1_0_2_2_1_0_1 : cutEval 4 w2437_state_0_1_0_2_2_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_0_1_0_2_2_1_0_1]
  rfl
#print axioms w2437_closed_0_1_0_2_2_1_0_1
end ShanDenseSearch
