import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_1_4_1_1_2 : CutState := ⟨13,[9232,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[290,1058]),(false,[322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[1120])],1,10⟩
theorem w2437_empty_4_0_1_4_1_1_2 : frontier 4 2 w2437_state_4_0_1_4_1_1_2 = [] := by decide +kernel
theorem w2437_closed_4_0_1_4_1_1_2 : cutEval 4 w2437_state_4_0_1_4_1_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_4_0_1_4_1_1_2]
  rfl
#print axioms w2437_closed_4_0_1_4_1_1_2
end ShanDenseSearch
