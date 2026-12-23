import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_4_3_0_0 : CutState := ⟨14,[8706,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042]),(false,[4130]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_0_1_4_3_0_0 : frontier 4 3 w2437_state_0_1_4_3_0_0 = [] := by decide +kernel
theorem w2437_closed_0_1_4_3_0_0 : cutEval 4 w2437_state_0_1_4_3_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_1_4_3_0_0]
  rfl
#print axioms w2437_closed_0_1_4_3_0_0
end ShanDenseSearch
