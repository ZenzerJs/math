import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_0_1_1 : CutState := ⟨13,[9224,4616,1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem w2436_frontier_0_0_1_0_1_1 : frontier 4 5 w2436_state_0_0_1_0_1_1 = [] := by decide +kernel
theorem w2436_closed_0_0_1_0_1_1 : cutEval 4 w2436_state_0_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_1_0_1_1]
  rfl
#print axioms w2436_closed_0_0_1_0_1_1
end ShanDenseSearch
