import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_0_1_2 : CutState := ⟨13,[9248,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,4113,8209]),(false,[161,4129]),(false,[522,1034,2058,4106]),(false,[530,1042]),(false,[162,546,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[164,292,2084]),(false,[196]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem w2436_frontier_0_0_2_0_1_2 : frontier 4 2 w2436_state_0_0_2_0_1_2 = [] := by decide +kernel
theorem w2436_closed_0_0_2_0_1_2 : cutEval 4 w2436_state_0_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_0_2_0_1_2]
  rfl
#print axioms w2436_closed_0_0_2_0_1_2
end ShanDenseSearch
