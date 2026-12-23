import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_0_0_1 : CutState := ⟨14,[9220,4640,1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248,10256]),(false,[145,4113,8209]),(false,[161]),(false,[266,522,1034,2058,4106,8202]),(false,[1042]),(false,[162,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148]),(false,[164,2084]),(false,[196,4164]),(false,[1104]),(false,[224,1120,2144])],2,10⟩
theorem w2437_empty_7_0_4_0_0_1 : frontier 4 3 w2437_state_7_0_4_0_0_1 = [] := by decide +kernel
theorem w2437_closed_7_0_4_0_0_1 : cutEval 4 w2437_state_7_0_4_0_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_4_0_0_1]
  rfl
#print axioms w2437_closed_7_0_4_0_0_1
end ShanDenseSearch
