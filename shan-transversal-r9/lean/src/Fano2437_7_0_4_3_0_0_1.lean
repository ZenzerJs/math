import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_4_3_0_0_1_0
import Fano2437_7_0_4_3_0_0_1_1
import Fano2437_7_0_4_3_0_0_1_2
import Fano2437_7_0_4_3_0_0_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_3_0_0_1 : CutState := ⟨13,[6160,9217,4609,1568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,8210]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,8212]),(false,[164,2084,4132]),(false,[196]),(false,[208,1104,8272]),(false,[224,2144,4192])],1,10⟩
theorem w2437_kids_7_0_4_3_0_0_1 : frontier 4 1 w2437_state_7_0_4_3_0_0_1 = [w2437_state_7_0_4_3_0_0_1_0,w2437_state_7_0_4_3_0_0_1_1,w2437_state_7_0_4_3_0_0_1_2,w2437_state_7_0_4_3_0_0_1_3] := by decide +kernel
theorem w2437_closed_7_0_4_3_0_0_1 : cutEval 4 w2437_state_7_0_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_4_3_0_0_1]
  simp [w2437_closed_7_0_4_3_0_0_1_0,w2437_closed_7_0_4_3_0_0_1_1,w2437_closed_7_0_4_3_0_0_1_2,w2437_closed_7_0_4_3_0_0_1_3]
#print axioms w2437_closed_7_0_4_3_0_0_1
end ShanDenseSearch
