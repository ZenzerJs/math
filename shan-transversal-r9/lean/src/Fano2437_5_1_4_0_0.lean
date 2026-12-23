import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_4_0_0 : CutState := ⟨15,[8706,2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,10⟩
theorem w2437_empty_5_1_4_0_0 : frontier 4 4 w2437_state_5_1_4_0_0 = [] := by decide +kernel
theorem w2437_closed_5_1_4_0_0 : cutEval 4 w2437_state_5_1_4_0_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_4_0_0]
  rfl
#print axioms w2437_closed_5_1_4_0_0
end ShanDenseSearch
