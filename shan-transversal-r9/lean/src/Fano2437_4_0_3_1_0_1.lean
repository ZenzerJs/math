import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_1_0_1 : CutState := ⟨14,[8712,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[592,1104]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_4_0_3_1_0_1 : frontier 4 3 w2437_state_4_0_3_1_0_1 = [] := by decide +kernel
theorem w2437_closed_4_0_3_1_0_1 : cutEval 4 w2437_state_4_0_3_1_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_3_1_0_1]
  rfl
#print axioms w2437_closed_4_0_3_1_0_1
end ShanDenseSearch
