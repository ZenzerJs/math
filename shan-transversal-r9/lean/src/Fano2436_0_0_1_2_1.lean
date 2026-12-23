import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_2_1 : CutState := ⟨14,[4616,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6160]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,2128,4176]),(false,[224,608,1120,4192])],2,11⟩
theorem w2436_frontier_0_0_1_2_1 : frontier 4 5 w2436_state_0_0_1_2_1 = [] := by decide +kernel
theorem w2436_closed_0_0_1_2_1 : cutEval 4 w2436_state_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_1_2_1]
  rfl
#print axioms w2436_closed_0_0_1_2_1
end ShanDenseSearch
