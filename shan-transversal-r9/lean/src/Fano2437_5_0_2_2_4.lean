import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_2_2_4_0
import Fano2437_5_0_2_2_4_1
import Fano2437_5_0_2_2_4_2
import Fano2437_5_0_2_2_4_3
import Fano2437_5_0_2_2_4_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_2_4 : CutState := ⟨15,[8736,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[2144])],3,10⟩
theorem w2437_kids_5_0_2_2_4 : frontier 4 1 w2437_state_5_0_2_2_4 = [w2437_state_5_0_2_2_4_0,w2437_state_5_0_2_2_4_1,w2437_state_5_0_2_2_4_2,w2437_state_5_0_2_2_4_3,w2437_state_5_0_2_2_4_4] := by decide +kernel
theorem w2437_closed_5_0_2_2_4 : cutEval 4 w2437_state_5_0_2_2_4 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_2_2_4]
  simp [w2437_closed_5_0_2_2_4_0,w2437_closed_5_0_2_2_4_1,w2437_closed_5_0_2_2_4_2,w2437_closed_5_0_2_2_4_3,w2437_closed_5_0_2_2_4_4]
#print axioms w2437_closed_5_0_2_2_4
end ShanDenseSearch
