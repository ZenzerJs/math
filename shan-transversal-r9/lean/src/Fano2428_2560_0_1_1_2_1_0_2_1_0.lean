import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_2_1_0_2_1_0 : CutState := ⟨14,[137,10256,6176,9217,8706,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(false,[529,4113]),(false,[545]),(false,[577]),(false,[2058,4106]),(false,[146,274,1042,4114]),(false,[162]),(false,[]),(false,[2060]),(false,[148]),(false,[164,292,1060,8228]),(false,[8260]),(false,[2120]),(false,[]),(false,[8288])],0,9⟩
theorem w2428_empty_2560_0_1_1_2_1_0_2_1_0 : frontier 4 4 w2428_state_2560_0_1_1_2_1_0_2_1_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_2_1_0_2_1_0 : cutEval 4 w2428_state_2560_0_1_1_2_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_1_1_2_1_0_2_1_0]
  rfl
#print axioms w2428_closed_2560_0_1_1_2_1_0_2_1_0
end ShanDenseSearch
