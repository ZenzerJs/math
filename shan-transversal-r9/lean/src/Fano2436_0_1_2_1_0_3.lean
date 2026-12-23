import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_0_3 : CutState := ⟨13,[9248,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[194,578,1090,4162]),(false,[2060,4108]),(false,[276,8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224])],1,11⟩
theorem w2436_frontier_0_1_2_1_0_3 : frontier 4 3 w2436_state_0_1_2_1_0_3 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_0_3 : cutEval 4 w2436_state_0_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 3, w2436_frontier_0_1_2_1_0_3]
  rfl
#print axioms w2436_closed_0_1_2_1_0_3
end ShanDenseSearch
