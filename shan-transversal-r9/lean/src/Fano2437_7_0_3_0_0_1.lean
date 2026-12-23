import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_0_0_1 : CutState := ⟨14,[9220,4624,1537,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248,10272]),(false,[145]),(false,[161,4129,8225]),(false,[266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,2068]),(false,[164]),(false,[196,4164]),(false,[208,1104,2128]),(false,[1120])],2,10⟩
theorem w2437_empty_7_0_3_0_0_1 : frontier 4 3 w2437_state_7_0_3_0_0_1 = [] := by decide +kernel
theorem w2437_closed_7_0_3_0_0_1 : cutEval 4 w2437_state_7_0_3_0_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_3_0_0_1]
  rfl
#print axioms w2437_closed_7_0_3_0_0_1
end ShanDenseSearch
