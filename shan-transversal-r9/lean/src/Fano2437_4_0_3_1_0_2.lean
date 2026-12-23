import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_3_1_0_2_0
import Fano2437_4_0_3_1_0_2_1
import Fano2437_4_0_3_1_0_2_2
import Fano2437_4_0_3_1_0_2_3
import Fano2437_4_0_3_1_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_1_0_2 : CutState := ⟨14,[8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6152,6160,6176]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],2,10⟩
theorem w2437_kids_4_0_3_1_0_2 : frontier 4 1 w2437_state_4_0_3_1_0_2 = [w2437_state_4_0_3_1_0_2_0,w2437_state_4_0_3_1_0_2_1,w2437_state_4_0_3_1_0_2_2,w2437_state_4_0_3_1_0_2_3,w2437_state_4_0_3_1_0_2_4] := by decide +kernel
theorem w2437_closed_4_0_3_1_0_2 : cutEval 4 w2437_state_4_0_3_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_3_1_0_2]
  simp [w2437_closed_4_0_3_1_0_2_0,w2437_closed_4_0_3_1_0_2_1,w2437_closed_4_0_3_1_0_2_2,w2437_closed_4_0_3_1_0_2_3,w2437_closed_4_0_3_1_0_2_4]
#print axioms w2437_closed_4_0_3_1_0_2
end ShanDenseSearch
