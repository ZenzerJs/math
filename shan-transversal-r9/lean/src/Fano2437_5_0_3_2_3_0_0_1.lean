import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_2_3_0_0_1_0
import Fano2437_5_0_3_2_3_0_0_1_1
import Fano2437_5_0_3_2_3_0_0_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_2_3_0_0_1 : CutState := ⟨12,[10244,6160,9217,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[290,2082]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[532,1044]),(false,[164,292]),(false,[196,324]),(false,[592]),(false,[2144])],0,10⟩
theorem w2437_kids_5_0_3_2_3_0_0_1 : frontier 4 1 w2437_state_5_0_3_2_3_0_0_1 = [w2437_state_5_0_3_2_3_0_0_1_0,w2437_state_5_0_3_2_3_0_0_1_1,w2437_state_5_0_3_2_3_0_0_1_2] := by decide +kernel
theorem w2437_closed_5_0_3_2_3_0_0_1 : cutEval 4 w2437_state_5_0_3_2_3_0_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3_2_3_0_0_1]
  simp [w2437_closed_5_0_3_2_3_0_0_1_0,w2437_closed_5_0_3_2_3_0_0_1_1,w2437_closed_5_0_3_2_3_0_0_1_2]
#print axioms w2437_closed_5_0_3_2_3_0_0_1
end ShanDenseSearch
