import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_0_2_2_0
import Fano2437_3_1_0_2_2_1
import Fano2437_3_1_0_2_2_2
import Fano2437_3_1_0_2_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_2_2 : CutState := ⟨15,[4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9224,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[2144])],3,10⟩
theorem w2437_kids_3_1_0_2_2 : frontier 4 1 w2437_state_3_1_0_2_2 = [w2437_state_3_1_0_2_2_0,w2437_state_3_1_0_2_2_1,w2437_state_3_1_0_2_2_2,w2437_state_3_1_0_2_2_3] := by decide +kernel
theorem w2437_closed_3_1_0_2_2 : cutEval 4 w2437_state_3_1_0_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_0_2_2]
  simp [w2437_closed_3_1_0_2_2_0,w2437_closed_3_1_0_2_2_1,w2437_closed_3_1_0_2_2_2,w2437_closed_3_1_0_2_2_3]
#print axioms w2437_closed_3_1_0_2_2
end ShanDenseSearch
