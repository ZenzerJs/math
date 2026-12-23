import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_4_2_3_0_1_0
import Fano2437_5_0_4_2_3_0_1_1
import Fano2437_5_0_4_2_3_0_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_2_3_0_1 : CutState := ⟨13,[6176,9217,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,545]),(false,[138,266,1034,4106,8202]),(false,[146,274,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[2128]),(false,[608])],1,10⟩
theorem w2437_kids_5_0_4_2_3_0_1 : frontier 4 1 w2437_state_5_0_4_2_3_0_1 = [w2437_state_5_0_4_2_3_0_1_0,w2437_state_5_0_4_2_3_0_1_1,w2437_state_5_0_4_2_3_0_1_2] := by decide +kernel
theorem w2437_closed_5_0_4_2_3_0_1 : cutEval 4 w2437_state_5_0_4_2_3_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_4_2_3_0_1]
  simp [w2437_closed_5_0_4_2_3_0_1_0,w2437_closed_5_0_4_2_3_0_1_1,w2437_closed_5_0_4_2_3_0_1_2]
#print axioms w2437_closed_5_0_4_2_3_0_1
end ShanDenseSearch
