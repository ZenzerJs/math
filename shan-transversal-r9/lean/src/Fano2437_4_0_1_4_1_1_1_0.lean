import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_1_4_1_1_1_0 : CutState := ⟨12,[6146,9224,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266]),(false,[]),(false,[162,290,1058]),(false,[194,322]),(false,[140,2060]),(false,[532]),(false,[]),(false,[]),(false,[592]),(false,[224,1120])],0,10⟩
theorem w2437_empty_4_0_1_4_1_1_1_0 : frontier 4 1 w2437_state_4_0_1_4_1_1_1_0 = [] := by decide +kernel
theorem w2437_closed_4_0_1_4_1_1_1_0 : cutEval 4 w2437_state_4_0_1_4_1_1_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_1_4_1_1_1_0]
  rfl
#print axioms w2437_closed_4_0_1_4_1_1_1_0
end ShanDenseSearch
