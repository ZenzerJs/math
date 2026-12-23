import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_0_2 : CutState := ⟨13,[9232,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[194,578,1090,4162]),(false,[2060,4108]),(false,[148,276,2068,4116]),(false,[292,8228]),(false,[2116,4164]),(false,[208]),(false,[1120,8288])],1,11⟩
theorem w2436_frontier_0_1_2_1_0_2 : frontier 4 4 w2436_state_0_1_2_1_0_2 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_0_2 : cutEval 4 w2436_state_0_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_1_2_1_0_2]
  rfl
#print axioms w2436_closed_0_1_2_1_0_2
end ShanDenseSearch
