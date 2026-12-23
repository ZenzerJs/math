import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_0_1_1 : CutState := ⟨13,[9232,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,4113]),(false,[161,4129,8225]),(false,[522,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[196]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem w2436_frontier_0_0_2_0_1_1 : frontier 4 2 w2436_state_0_0_2_0_1_1 = [] := by decide +kernel
theorem w2436_closed_0_0_2_0_1_1 : cutEval 4 w2436_state_0_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_0_2_0_1_1]
  rfl
#print axioms w2436_closed_0_0_2_0_1_1
end ShanDenseSearch
