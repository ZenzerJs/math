import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_1_2_2 : CutState := ⟨14,[9220,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10241,10256,10272]),(false,[273,529,1041,2065,4113,8209]),(false,[289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530]),(false,[546]),(false,[578]),(false,[140]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[1104]),(false,[1120])],2,10⟩
theorem w2437_empty_6_1_2_1_2_2 : frontier 4 1 w2437_state_6_1_2_1_2_2 = [] := by decide +kernel
theorem w2437_closed_6_1_2_1_2_2 : cutEval 4 w2437_state_6_1_2_1_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_6_1_2_1_2_2]
  rfl
#print axioms w2437_closed_6_1_2_1_2_2
end ShanDenseSearch
