import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_0_1_0 : CutState := ⟨13,[9220,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem w2436_frontier_0_0_2_0_1_0 : frontier 4 5 w2436_state_0_0_2_0_1_0 = [] := by decide +kernel
theorem w2436_closed_0_0_2_0_1_0 : cutEval 4 w2436_state_0_0_2_0_1_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_2_0_1_0]
  rfl
#print axioms w2436_closed_0_0_2_0_1_0
end ShanDenseSearch
