import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_1_3_1_1_3 : CutState := ⟨13,[9248,8706,4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,1042]),(false,[2082]),(false,[322,2114]),(false,[140,1036,2060]),(false,[1044]),(false,[548]),(false,[]),(false,[1104]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_4_0_1_3_1_1_3 : frontier 4 2 w2437_state_4_0_1_3_1_1_3 = [] := by decide +kernel
theorem w2437_closed_4_0_1_3_1_1_3 : cutEval 4 w2437_state_4_0_1_3_1_1_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_4_0_1_3_1_1_3]
  rfl
#print axioms w2437_closed_4_0_1_3_1_1_3
end ShanDenseSearch
