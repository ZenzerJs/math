import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_3_0
import Fano2437_2_0_2_3_1
import Fano2437_2_0_2_3_2
import Fano2437_2_0_2_3_3
import Fano2437_2_0_2_3_4
import Fano2437_2_0_2_3_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_3 : CutState := ⟨16,[4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120])],4,10⟩
theorem w2437_kids_2_0_2_3 : frontier 4 1 w2437_state_2_0_2_3 = [w2437_state_2_0_2_3_0,w2437_state_2_0_2_3_1,w2437_state_2_0_2_3_2,w2437_state_2_0_2_3_3,w2437_state_2_0_2_3_4,w2437_state_2_0_2_3_5] := by decide +kernel
theorem w2437_closed_2_0_2_3 : cutEval 4 w2437_state_2_0_2_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_3]
  simp [w2437_closed_2_0_2_3_0,w2437_closed_2_0_2_3_1,w2437_closed_2_0_2_3_2,w2437_closed_2_0_2_3_3,w2437_closed_2_0_2_3_4,w2437_closed_2_0_2_3_5]
#print axioms w2437_closed_2_0_2_3
end ShanDenseSearch
