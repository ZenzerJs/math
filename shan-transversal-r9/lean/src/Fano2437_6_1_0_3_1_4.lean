import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_0_3_1_4_0
import Fano2437_6_1_0_3_1_4_1
import Fano2437_6_1_0_3_1_4_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_3_1_4 : CutState := ⟨14,[9248,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10244,10248]),(false,[1041,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[276,8212]),(false,[2084,4132]),(false,[324,2116,8260]),(false,[1104]),(false,[608,2144,4192])],2,10⟩
theorem w2437_kids_6_1_0_3_1_4 : frontier 4 1 w2437_state_6_1_0_3_1_4 = [w2437_state_6_1_0_3_1_4_0,w2437_state_6_1_0_3_1_4_1,w2437_state_6_1_0_3_1_4_2] := by decide +kernel
theorem w2437_closed_6_1_0_3_1_4 : cutEval 4 w2437_state_6_1_0_3_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_0_3_1_4]
  simp [w2437_closed_6_1_0_3_1_4_0,w2437_closed_6_1_0_3_1_4_1,w2437_closed_6_1_0_3_1_4_2]
#print axioms w2437_closed_6_1_0_3_1_4
end ShanDenseSearch
