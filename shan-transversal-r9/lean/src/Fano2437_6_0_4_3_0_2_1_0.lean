import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_4_3_0_2_1_0_0
import Fano2437_6_0_4_3_0_2_1_0_1
import Fano2437_6_0_4_3_0_2_1_0_2
import Fano2437_6_0_4_3_0_2_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_2_1_0 : CutState := ⟨12,[10242,6152,9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034]),(false,[146,274,1042]),(false,[546]),(false,[]),(false,[140,268,524]),(false,[276]),(false,[2084]),(false,[2116]),(false,[336]),(false,[608,2144,4192])],0,10⟩
theorem w2437_kids_6_0_4_3_0_2_1_0 : frontier 4 1 w2437_state_6_0_4_3_0_2_1_0 = [w2437_state_6_0_4_3_0_2_1_0_0,w2437_state_6_0_4_3_0_2_1_0_1,w2437_state_6_0_4_3_0_2_1_0_2,w2437_state_6_0_4_3_0_2_1_0_3] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_2_1_0 : cutEval 4 w2437_state_6_0_4_3_0_2_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_4_3_0_2_1_0]
  simp [w2437_closed_6_0_4_3_0_2_1_0_0,w2437_closed_6_0_4_3_0_2_1_0_1,w2437_closed_6_0_4_3_0_2_1_0_2,w2437_closed_6_0_4_3_0_2_1_0_3]
#print axioms w2437_closed_6_0_4_3_0_2_1_0
end ShanDenseSearch
