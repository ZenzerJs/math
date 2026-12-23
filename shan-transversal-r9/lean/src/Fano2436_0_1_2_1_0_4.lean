import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_0_4 : CutState := ⟨13,[4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem w2436_frontier_0_1_2_1_0_4 : frontier 4 1 w2436_state_0_1_2_1_0_4 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_0_4 : cutEval 4 w2436_state_0_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_1_2_1_0_4]
  rfl
#print axioms w2436_closed_0_1_2_1_0_4
end ShanDenseSearch
