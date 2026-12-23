import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_2_0_0_0_3 : CutState := ⟨12,[6152,9218,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_empty_2_1_2_2_0_0_0_3 : frontier 4 1 w2437_state_2_1_2_2_0_0_0_3 = [] := by decide +kernel
theorem w2437_closed_2_1_2_2_0_0_0_3 : cutEval 4 w2437_state_2_1_2_2_0_0_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_1_2_2_0_0_0_3]
  rfl
#print axioms w2437_closed_2_1_2_2_0_0_0_3
end ShanDenseSearch
