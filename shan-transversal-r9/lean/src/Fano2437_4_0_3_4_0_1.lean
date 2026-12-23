import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_3_4_0_1_0
import Fano2437_4_0_3_4_0_1_1
import Fano2437_4_0_3_4_0_1_2
import Fano2437_4_0_3_4_0_1_3
import Fano2437_4_0_3_4_0_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_4_0_1 : CutState := ⟨14,[8708,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6146,6148,6152,6160]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_kids_4_0_3_4_0_1 : frontier 4 1 w2437_state_4_0_3_4_0_1 = [w2437_state_4_0_3_4_0_1_0,w2437_state_4_0_3_4_0_1_1,w2437_state_4_0_3_4_0_1_2,w2437_state_4_0_3_4_0_1_3,w2437_state_4_0_3_4_0_1_4] := by decide +kernel
theorem w2437_closed_4_0_3_4_0_1 : cutEval 4 w2437_state_4_0_3_4_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_3_4_0_1]
  simp [w2437_closed_4_0_3_4_0_1_0,w2437_closed_4_0_3_4_0_1_1,w2437_closed_4_0_3_4_0_1_2,w2437_closed_4_0_3_4_0_1_3,w2437_closed_4_0_3_4_0_1_4]
#print axioms w2437_closed_4_0_3_4_0_1
end ShanDenseSearch
