import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_0_3_1 : CutState := ⟨14,[9218,8736,2562,1544,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[162,290,4130]),(false,[194,322,4162]),(false,[140,268,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[592,1104,8272]),(false,[224,1120,4192])],2,10⟩
theorem w2437_empty_1_0_1_0_3_1 : frontier 4 1 w2437_state_1_0_1_0_3_1 = [] := by decide +kernel
theorem w2437_closed_1_0_1_0_3_1 : cutEval 4 w2437_state_1_0_1_0_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_1_0_3_1]
  rfl
#print axioms w2437_closed_1_0_1_0_3_1
end ShanDenseSearch
