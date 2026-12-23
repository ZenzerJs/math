import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_0_2_1 : CutState := ⟨14,[9218,8712,2562,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,4106]),(false,[146,4114]),(false,[162,290,4130]),(false,[194,322,4162]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,1104,8272]),(false,[8288])],2,10⟩
theorem w2437_empty_1_0_3_0_2_1 : frontier 4 2 w2437_state_1_0_3_0_2_1 = [] := by decide +kernel
theorem w2437_closed_1_0_3_0_2_1 : cutEval 4 w2437_state_1_0_3_0_2_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_3_0_2_1]
  rfl
#print axioms w2437_closed_1_0_3_0_2_1
end ShanDenseSearch
