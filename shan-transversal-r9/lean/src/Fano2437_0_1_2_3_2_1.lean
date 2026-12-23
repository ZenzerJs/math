import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_3_2_1 : CutState := ⟨14,[8706,4612,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,10⟩
theorem w2437_empty_0_1_2_3_2_1 : frontier 4 6 w2437_state_0_1_2_3_2_1 = [] := by decide +kernel
theorem w2437_closed_0_1_2_3_2_1 : cutEval 4 w2437_state_0_1_2_3_2_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_0_1_2_3_2_1]
  rfl
#print axioms w2437_closed_0_1_2_3_2_1
end ShanDenseSearch
