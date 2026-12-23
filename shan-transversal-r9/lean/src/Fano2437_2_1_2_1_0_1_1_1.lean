import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_0_1_1_1 : CutState := ⟨12,[10272,6152,9220,8705,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[1090,8258]),(false,[140,524]),(false,[2068]),(false,[164,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem w2437_empty_2_1_2_1_0_1_1_1 : frontier 4 4 w2437_state_2_1_2_1_0_1_1_1 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_0_1_1_1 : cutEval 4 w2437_state_2_1_2_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_2_1_0_1_1_1]
  rfl
#print axioms w2437_closed_2_1_2_1_0_1_1_1
end ShanDenseSearch
