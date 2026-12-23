import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_0_0_0 : CutState := ⟨14,[9218,4640,1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248,10256]),(false,[145,4113,8209]),(false,[161]),(false,[138,266,522,2058,4106]),(false,[146]),(false,[162,2082]),(false,[194,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[1044]),(false,[164,1060]),(false,[]),(false,[1104]),(false,[224,1120,2144])],2,10⟩
theorem w2437_empty_7_0_4_0_0_0 : frontier 4 3 w2437_state_7_0_4_0_0_0 = [] := by decide +kernel
theorem w2437_closed_7_0_4_0_0_0 : cutEval 4 w2437_state_7_0_4_0_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_4_0_0_0]
  rfl
#print axioms w2437_closed_7_0_4_0_0_0
end ShanDenseSearch
