import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_0_3_0_1_0
import Fano2437_2_0_2_0_3_0_1_1
import Fano2437_2_0_2_0_3_0_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_0_3_0_1 : CutState := ⟨13,[6160,9217,8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196]),(false,[1104,8272]),(false,[352,2144])],1,10⟩
theorem w2437_kids_2_0_2_0_3_0_1 : frontier 4 1 w2437_state_2_0_2_0_3_0_1 = [w2437_state_2_0_2_0_3_0_1_0,w2437_state_2_0_2_0_3_0_1_1,w2437_state_2_0_2_0_3_0_1_2] := by decide +kernel
theorem w2437_closed_2_0_2_0_3_0_1 : cutEval 4 w2437_state_2_0_2_0_3_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_0_3_0_1]
  simp [w2437_closed_2_0_2_0_3_0_1_0,w2437_closed_2_0_2_0_3_0_1_1,w2437_closed_2_0_2_0_3_0_1_2]
#print axioms w2437_closed_2_0_2_0_3_0_1
end ShanDenseSearch
