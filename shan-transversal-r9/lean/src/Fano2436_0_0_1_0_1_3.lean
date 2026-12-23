import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_0_1_3 : CutState := ⟨13,[9248,4616,1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,4113,8209]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[274,1042,8210]),(false,[162,290,2082]),(false,[]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,548,2084,4132]),(false,[4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem w2436_frontier_0_0_1_0_1_3 : frontier 4 2 w2436_state_0_0_1_0_1_3 = [] := by decide +kernel
theorem w2436_closed_0_0_1_0_1_3 : cutEval 4 w2436_state_0_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_0_1_0_1_3]
  rfl
#print axioms w2436_closed_0_0_1_0_1_3
end ShanDenseSearch
