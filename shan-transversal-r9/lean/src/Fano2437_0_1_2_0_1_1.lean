import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_0_1_1 : CutState := ⟨14,[8720,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[8228]),(false,[2116]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_0_1_2_0_1_1 : frontier 4 3 w2437_state_0_1_2_0_1_1 = [] := by decide +kernel
theorem w2437_closed_0_1_2_0_1_1 : cutEval 4 w2437_state_0_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_1_2_0_1_1]
  rfl
#print axioms w2437_closed_0_1_2_0_1_1
end ShanDenseSearch
