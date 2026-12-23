import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_1_0_1_0
import Fano2437_0_0_2_1_0_1_1
import Fano2437_0_0_2_1_0_1_2
import Fano2437_0_0_2_1_0_1_3
import Fano2437_0_0_2_1_0_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_1_0_1 : CutState := ⟨14,[8720,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10242,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_kids_0_0_2_1_0_1 : frontier 4 1 w2437_state_0_0_2_1_0_1 = [w2437_state_0_0_2_1_0_1_0,w2437_state_0_0_2_1_0_1_1,w2437_state_0_0_2_1_0_1_2,w2437_state_0_0_2_1_0_1_3,w2437_state_0_0_2_1_0_1_4] := by decide +kernel
theorem w2437_closed_0_0_2_1_0_1 : cutEval 4 w2437_state_0_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_1_0_1]
  simp [w2437_closed_0_0_2_1_0_1_0,w2437_closed_0_0_2_1_0_1_1,w2437_closed_0_0_2_1_0_1_2,w2437_closed_0_0_2_1_0_1_3,w2437_closed_0_0_2_1_0_1_4]
#print axioms w2437_closed_0_0_2_1_0_1
end ShanDenseSearch
