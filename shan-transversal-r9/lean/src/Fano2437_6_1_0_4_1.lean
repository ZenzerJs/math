import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_0_4_1_0
import Fano2437_6_1_0_4_1_1
import Fano2437_6_1_0_4_1_2
import Fano2437_6_1_0_4_1_3
import Fano2437_6_1_0_4_1_4
import Fano2437_6_1_0_4_1_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1 : CutState := ⟨15,[4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,10⟩
theorem w2437_kids_6_1_0_4_1 : frontier 4 1 w2437_state_6_1_0_4_1 = [w2437_state_6_1_0_4_1_0,w2437_state_6_1_0_4_1_1,w2437_state_6_1_0_4_1_2,w2437_state_6_1_0_4_1_3,w2437_state_6_1_0_4_1_4,w2437_state_6_1_0_4_1_5] := by decide +kernel
theorem w2437_closed_6_1_0_4_1 : cutEval 4 w2437_state_6_1_0_4_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_0_4_1]
  simp [w2437_closed_6_1_0_4_1_0,w2437_closed_6_1_0_4_1_1,w2437_closed_6_1_0_4_1_2,w2437_closed_6_1_0_4_1_3,w2437_closed_6_1_0_4_1_4,w2437_closed_6_1_0_4_1_5]
#print axioms w2437_closed_6_1_0_4_1
end ShanDenseSearch
