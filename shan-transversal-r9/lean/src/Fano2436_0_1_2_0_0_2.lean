import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_0_0_2 : CutState := ⟨13,[9248,4609,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,4106]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162]),(false,[524,1036,2060,4108]),(false,[]),(false,[164,4132]),(false,[4164]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem w2436_frontier_0_1_2_0_0_2 : frontier 4 4 w2436_state_0_1_2_0_0_2 = [] := by decide +kernel
theorem w2436_closed_0_1_2_0_0_2 : cutEval 4 w2436_state_0_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_1_2_0_0_2]
  rfl
#print axioms w2436_closed_0_1_2_0_0_2
end ShanDenseSearch
