import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_2_1_0_0_0_0_0
import Fano2437_5_1_2_1_0_0_0_0_1
import Fano2437_5_1_2_1_0_0_0_0_2
import Fano2437_5_1_2_1_0_0_0_0_3
import Fano2437_5_1_2_1_0_0_0_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_1_0_0_0_0 : CutState := ⟨12,[10256,6152,9218,8705,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522]),(false,[530,4114]),(false,[]),(false,[578]),(false,[140,1036]),(false,[148,276]),(false,[292,8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_kids_5_1_2_1_0_0_0_0 : frontier 4 1 w2437_state_5_1_2_1_0_0_0_0 = [w2437_state_5_1_2_1_0_0_0_0_0,w2437_state_5_1_2_1_0_0_0_0_1,w2437_state_5_1_2_1_0_0_0_0_2,w2437_state_5_1_2_1_0_0_0_0_3,w2437_state_5_1_2_1_0_0_0_0_4] := by decide +kernel
theorem w2437_closed_5_1_2_1_0_0_0_0 : cutEval 4 w2437_state_5_1_2_1_0_0_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_2_1_0_0_0_0]
  simp [w2437_closed_5_1_2_1_0_0_0_0_0,w2437_closed_5_1_2_1_0_0_0_0_1,w2437_closed_5_1_2_1_0_0_0_0_2,w2437_closed_5_1_2_1_0_0_0_0_3,w2437_closed_5_1_2_1_0_0_0_0_4]
#print axioms w2437_closed_5_1_2_1_0_0_0_0
end ShanDenseSearch
