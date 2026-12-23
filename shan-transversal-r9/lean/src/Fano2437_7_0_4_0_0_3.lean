import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_0_0_3 : CutState := ⟨14,[9232,4640,1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244,10248]),(false,[145,4113]),(false,[161]),(false,[266,522,1034,2058,4106,8202]),(false,[146]),(false,[162,1058]),(false,[4162]),(false,[268,524,1036,2060,4108,8204]),(false,[148]),(false,[164,1060]),(false,[4164]),(false,[208]),(false,[224,1120])],2,10⟩
theorem w2437_empty_7_0_4_0_0_3 : frontier 4 3 w2437_state_7_0_4_0_0_3 = [] := by decide +kernel
theorem w2437_closed_7_0_4_0_0_3 : cutEval 4 w2437_state_7_0_4_0_0_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_4_0_0_3]
  rfl
#print axioms w2437_closed_7_0_4_0_0_3
end ShanDenseSearch
