import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_2_0_3_2_0
import Fano2437_0_0_2_2_0_3_2_1
import Fano2437_0_0_2_2_0_3_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_0_3_2 : CutState := ⟨13,[6160,8736,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],1,10⟩
theorem w2437_kids_0_0_2_2_0_3_2 : frontier 4 1 w2437_state_0_0_2_2_0_3_2 = [w2437_state_0_0_2_2_0_3_2_0,w2437_state_0_0_2_2_0_3_2_1,w2437_state_0_0_2_2_0_3_2_2] := by decide +kernel
theorem w2437_closed_0_0_2_2_0_3_2 : cutEval 4 w2437_state_0_0_2_2_0_3_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_2_0_3_2]
  simp [w2437_closed_0_0_2_2_0_3_2_0,w2437_closed_0_0_2_2_0_3_2_1,w2437_closed_0_0_2_2_0_3_2_2]
#print axioms w2437_closed_0_0_2_2_0_3_2
end ShanDenseSearch
