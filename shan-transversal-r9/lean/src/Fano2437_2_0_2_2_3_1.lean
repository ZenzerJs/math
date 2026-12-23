import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_3_1 : CutState := ⟨14,[9220,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058]),(false,[]),(false,[140,2060]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,10⟩
theorem w2437_empty_2_0_2_2_3_1 : frontier 4 2 w2437_state_2_0_2_2_3_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_3_1 : cutEval 4 w2437_state_2_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_2_2_3_1]
  rfl
#print axioms w2437_closed_2_0_2_2_3_1
end ShanDenseSearch
