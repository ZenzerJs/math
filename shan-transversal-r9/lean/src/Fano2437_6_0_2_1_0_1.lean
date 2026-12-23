import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_1_0_1_0
import Fano2437_6_0_2_1_0_1_1
import Fano2437_6_0_2_1_0_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_1_0_1 : CutState := ⟨14,[9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_kids_6_0_2_1_0_1 : frontier 4 1 w2437_state_6_0_2_1_0_1 = [w2437_state_6_0_2_1_0_1_0,w2437_state_6_0_2_1_0_1_1,w2437_state_6_0_2_1_0_1_2] := by decide +kernel
theorem w2437_closed_6_0_2_1_0_1 : cutEval 4 w2437_state_6_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_1_0_1]
  simp [w2437_closed_6_0_2_1_0_1_0,w2437_closed_6_0_2_1_0_1_1,w2437_closed_6_0_2_1_0_1_2]
#print axioms w2437_closed_6_0_2_1_0_1
end ShanDenseSearch
