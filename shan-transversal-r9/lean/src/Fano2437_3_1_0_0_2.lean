import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_0_0_2_0
import Fano2437_3_1_0_0_2_1
import Fano2437_3_1_0_0_2_2
import Fano2437_3_1_0_0_2_3
import Fano2437_3_1_0_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_0_2 : CutState := ⟨15,[4640,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9218,9224,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_kids_3_1_0_0_2 : frontier 4 1 w2437_state_3_1_0_0_2 = [w2437_state_3_1_0_0_2_0,w2437_state_3_1_0_0_2_1,w2437_state_3_1_0_0_2_2,w2437_state_3_1_0_0_2_3,w2437_state_3_1_0_0_2_4] := by decide +kernel
theorem w2437_closed_3_1_0_0_2 : cutEval 4 w2437_state_3_1_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_0_0_2]
  simp [w2437_closed_3_1_0_0_2_0,w2437_closed_3_1_0_0_2_1,w2437_closed_3_1_0_0_2_2,w2437_closed_3_1_0_0_2_3,w2437_closed_3_1_0_0_2_4]
#print axioms w2437_closed_3_1_0_0_2
end ShanDenseSearch
