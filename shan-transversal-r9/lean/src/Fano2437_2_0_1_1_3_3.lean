import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_1_1_3_3 : CutState := ⟨14,[9232,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[290,1058]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[2116,4164]),(false,[592]),(false,[1120])],2,10⟩
theorem w2437_empty_2_0_1_1_3_3 : frontier 4 2 w2437_state_2_0_1_1_3_3 = [] := by decide +kernel
theorem w2437_closed_2_0_1_1_3_3 : cutEval 4 w2437_state_2_0_1_1_3_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_1_1_3_3]
  rfl
#print axioms w2437_closed_2_0_1_1_3_3
end ShanDenseSearch
