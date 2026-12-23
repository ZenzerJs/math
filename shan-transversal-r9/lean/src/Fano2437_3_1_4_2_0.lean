import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_4_2_0_0
import Fano2437_3_1_4_2_0_1
import Fano2437_3_1_4_2_0_2
import Fano2437_3_1_4_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_4_2_0 : CutState := ⟨15,[4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9224,9232]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[608,2144,4192])],3,10⟩
theorem w2437_kids_3_1_4_2_0 : frontier 4 1 w2437_state_3_1_4_2_0 = [w2437_state_3_1_4_2_0_0,w2437_state_3_1_4_2_0_1,w2437_state_3_1_4_2_0_2,w2437_state_3_1_4_2_0_3] := by decide +kernel
theorem w2437_closed_3_1_4_2_0 : cutEval 4 w2437_state_3_1_4_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_4_2_0]
  simp [w2437_closed_3_1_4_2_0_0,w2437_closed_3_1_4_2_0_1,w2437_closed_3_1_4_2_0_2,w2437_closed_3_1_4_2_0_3]
#print axioms w2437_closed_3_1_4_2_0
end ShanDenseSearch
