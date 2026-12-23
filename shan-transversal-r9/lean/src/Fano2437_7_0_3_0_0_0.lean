import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_0_0_0 : CutState := ⟨14,[9218,4624,1537,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248,10272]),(false,[145]),(false,[161,4129,8225]),(false,[138,266,522,2058,4106]),(false,[146,2066]),(false,[162]),(false,[194,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[1060]),(false,[]),(false,[208,1104,2128]),(false,[1120])],2,10⟩
theorem w2437_empty_7_0_3_0_0_0 : frontier 4 3 w2437_state_7_0_3_0_0_0 = [] := by decide +kernel
theorem w2437_closed_7_0_3_0_0_0 : cutEval 4 w2437_state_7_0_3_0_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_3_0_0_0]
  rfl
#print axioms w2437_closed_7_0_3_0_0_0
end ShanDenseSearch
