import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_0_2 : CutState := ⟨14,[4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem w2436_frontier_0_1_2_0_2 : frontier 4 4 w2436_state_0_1_2_0_2 = [] := by decide +kernel
theorem w2436_closed_0_1_2_0_2 : cutEval 4 w2436_state_0_1_2_0_2 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_1_2_0_2]
  rfl
#print axioms w2436_closed_0_1_2_0_2
end ShanDenseSearch
