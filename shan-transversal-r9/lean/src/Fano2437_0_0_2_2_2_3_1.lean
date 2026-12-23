import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_2_2_3_1_0
import Fano2437_0_0_2_2_2_3_1_1
import Fano2437_0_0_2_2_2_3_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_2_3_1 : CutState := ⟨13,[6160,8736,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[530,1042]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[2144])],1,10⟩
theorem w2437_kids_0_0_2_2_2_3_1 : frontier 4 1 w2437_state_0_0_2_2_2_3_1 = [w2437_state_0_0_2_2_2_3_1_0,w2437_state_0_0_2_2_2_3_1_1,w2437_state_0_0_2_2_2_3_1_2] := by decide +kernel
theorem w2437_closed_0_0_2_2_2_3_1 : cutEval 4 w2437_state_0_0_2_2_2_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_2_2_3_1]
  simp [w2437_closed_0_0_2_2_2_3_1_0,w2437_closed_0_0_2_2_2_3_1_1,w2437_closed_0_0_2_2_2_3_1_2]
#print axioms w2437_closed_0_0_2_2_2_3_1
end ShanDenseSearch
