import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_4_2_0
import Fano2437_5_0_4_2_1
import Fano2437_5_0_4_2_2
import Fano2437_5_0_4_2_3
import Fano2437_5_0_4_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_2 : CutState := ⟨16,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],4,10⟩
theorem w2437_kids_5_0_4_2 : frontier 4 1 w2437_state_5_0_4_2 = [w2437_state_5_0_4_2_0,w2437_state_5_0_4_2_1,w2437_state_5_0_4_2_2,w2437_state_5_0_4_2_3,w2437_state_5_0_4_2_4] := by decide +kernel
theorem w2437_closed_5_0_4_2 : cutEval 4 w2437_state_5_0_4_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_4_2]
  simp [w2437_closed_5_0_4_2_0,w2437_closed_5_0_4_2_1,w2437_closed_5_0_4_2_2,w2437_closed_5_0_4_2_3,w2437_closed_5_0_4_2_4]
#print axioms w2437_closed_5_0_4_2
end ShanDenseSearch
