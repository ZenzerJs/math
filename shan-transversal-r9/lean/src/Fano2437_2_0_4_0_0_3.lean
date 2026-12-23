import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_0_0_3 : CutState := ⟨14,[9232,8706,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10248]),(false,[145]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,2066]),(false,[162,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548,1060]),(false,[]),(false,[208,336,2128]),(false,[224,608,1120])],2,10⟩
theorem w2437_empty_2_0_4_0_0_3 : frontier 4 2 w2437_state_2_0_4_0_0_3 = [] := by decide +kernel
theorem w2437_closed_2_0_4_0_0_3 : cutEval 4 w2437_state_2_0_4_0_0_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_4_0_0_3]
  rfl
#print axioms w2437_closed_2_0_4_0_0_3
end ShanDenseSearch
