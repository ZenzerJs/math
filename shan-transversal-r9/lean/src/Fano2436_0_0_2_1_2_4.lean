import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_1_2_4 : CutState := ⟨13,[4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem w2436_frontier_0_0_2_1_2_4 : frontier 4 1 w2436_state_0_0_2_1_2_4 = [] := by decide +kernel
theorem w2436_closed_0_0_2_1_2_4 : cutEval 4 w2436_state_0_0_2_1_2_4 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_2_1_2_4]
  rfl
#print axioms w2436_closed_0_0_2_1_2_4
end ShanDenseSearch
