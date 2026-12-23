import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_2_4_3_0
import Fano2437_3_1_2_4_3_1
import Fano2437_3_1_2_4_3_2
import Fano2437_3_1_2_4_3_3
import Fano2437_3_1_2_4_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_2_4_3 : CutState := ⟨15,[4616,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],3,10⟩
theorem w2437_kids_3_1_2_4_3 : frontier 4 1 w2437_state_3_1_2_4_3 = [w2437_state_3_1_2_4_3_0,w2437_state_3_1_2_4_3_1,w2437_state_3_1_2_4_3_2,w2437_state_3_1_2_4_3_3,w2437_state_3_1_2_4_3_4] := by decide +kernel
theorem w2437_closed_3_1_2_4_3 : cutEval 4 w2437_state_3_1_2_4_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_2_4_3]
  simp [w2437_closed_3_1_2_4_3_0,w2437_closed_3_1_2_4_3_1,w2437_closed_3_1_2_4_3_2,w2437_closed_3_1_2_4_3_3,w2437_closed_3_1_2_4_3_4]
#print axioms w2437_closed_3_1_2_4_3
end ShanDenseSearch
