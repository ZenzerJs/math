import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_0_0_2_1_0 : CutState := ⟨12,[10256,6152,9220,4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042]),(false,[8226]),(false,[]),(false,[140,524]),(false,[148,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_empty_6_1_2_0_0_2_1_0 : frontier 4 4 w2437_state_6_1_2_0_0_2_1_0 = [] := by decide +kernel
theorem w2437_closed_6_1_2_0_0_2_1_0 : cutEval 4 w2437_state_6_1_2_0_0_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_1_2_0_0_2_1_0]
  rfl
#print axioms w2437_closed_6_1_2_0_0_2_1_0
end ShanDenseSearch
