import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_2_1_3_0
import Fano2437_0_0_2_2_1_3_1
import Fano2437_0_0_2_2_1_3_2
import Fano2437_0_0_2_2_1_3_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_3 : CutState := ⟨14,[8736,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],2,10⟩
theorem w2437_kids_0_0_2_2_1_3 : frontier 4 1 w2437_state_0_0_2_2_1_3 = [w2437_state_0_0_2_2_1_3_0,w2437_state_0_0_2_2_1_3_1,w2437_state_0_0_2_2_1_3_2,w2437_state_0_0_2_2_1_3_3] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_3 : cutEval 4 w2437_state_0_0_2_2_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_2_1_3]
  simp [w2437_closed_0_0_2_2_1_3_0,w2437_closed_0_0_2_2_1_3_1,w2437_closed_0_0_2_2_1_3_2,w2437_closed_0_0_2_2_1_3_3]
#print axioms w2437_closed_0_0_2_2_1_3
end ShanDenseSearch
