import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_0_1_3_2_0 : CutState := ⟨13,[6146,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138]),(false,[530,1042]),(false,[162,1058]),(false,[194]),(false,[140,268,2060]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592,1104]),(false,[224,1120])],1,10⟩
theorem w2437_empty_2_0_0_1_3_2_0 : frontier 4 2 w2437_state_2_0_0_1_3_2_0 = [] := by decide +kernel
theorem w2437_closed_2_0_0_1_3_2_0 : cutEval 4 w2437_state_2_0_0_1_3_2_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_0_1_3_2_0]
  rfl
#print axioms w2437_closed_2_0_0_1_3_2_0
end ShanDenseSearch
