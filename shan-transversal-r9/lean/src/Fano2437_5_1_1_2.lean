import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_1_2_0
import Fano2437_5_1_1_2_1
import Fano2437_5_1_1_2_2
import Fano2437_5_1_1_2_3
import Fano2437_5_1_1_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_1_2 : CutState := ⟨16,[2568,8452,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],4,10⟩
theorem w2437_kids_5_1_1_2 : frontier 4 1 w2437_state_5_1_1_2 = [w2437_state_5_1_1_2_0,w2437_state_5_1_1_2_1,w2437_state_5_1_1_2_2,w2437_state_5_1_1_2_3,w2437_state_5_1_1_2_4] := by decide +kernel
theorem w2437_closed_5_1_1_2 : cutEval 4 w2437_state_5_1_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_1_2]
  simp [w2437_closed_5_1_1_2_0,w2437_closed_5_1_1_2_1,w2437_closed_5_1_1_2_2,w2437_closed_5_1_1_2_3,w2437_closed_5_1_1_2_4]
#print axioms w2437_closed_5_1_1_2
end ShanDenseSearch
