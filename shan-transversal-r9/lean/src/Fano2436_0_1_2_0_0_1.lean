import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_0_0_1 : CutState := ⟨13,[9232,4609,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162]),(false,[524,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem w2436_frontier_0_1_2_0_0_1 : frontier 4 4 w2436_state_0_1_2_0_0_1 = [] := by decide +kernel
theorem w2436_closed_0_1_2_0_0_1 : cutEval 4 w2436_state_0_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_1_2_0_0_1]
  rfl
#print axioms w2436_closed_0_1_2_0_0_1
end ShanDenseSearch
