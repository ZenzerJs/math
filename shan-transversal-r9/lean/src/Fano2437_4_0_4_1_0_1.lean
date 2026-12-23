import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_1_0_1 : CutState := ⟨14,[8712,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[608,1120])],2,10⟩
theorem w2437_empty_4_0_4_1_0_1 : frontier 4 3 w2437_state_4_0_4_1_0_1 = [] := by decide +kernel
theorem w2437_closed_4_0_4_1_0_1 : cutEval 4 w2437_state_4_0_4_1_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_4_1_0_1]
  rfl
#print axioms w2437_closed_4_0_4_1_0_1
end ShanDenseSearch
