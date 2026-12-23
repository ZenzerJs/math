import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_4_3_3_1_0
import Fano2437_5_0_4_3_3_1_1
import Fano2437_5_0_4_3_3_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_3_1 : CutState := ⟨14,[9218,8712,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[324,8260]),(false,[1104,8272]),(false,[608])],2,10⟩
theorem w2437_kids_5_0_4_3_3_1 : frontier 4 1 w2437_state_5_0_4_3_3_1 = [w2437_state_5_0_4_3_3_1_0,w2437_state_5_0_4_3_3_1_1,w2437_state_5_0_4_3_3_1_2] := by decide +kernel
theorem w2437_closed_5_0_4_3_3_1 : cutEval 4 w2437_state_5_0_4_3_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_4_3_3_1]
  simp [w2437_closed_5_0_4_3_3_1_0,w2437_closed_5_0_4_3_3_1_1,w2437_closed_5_0_4_3_3_1_2]
#print axioms w2437_closed_5_0_4_3_3_1
end ShanDenseSearch
