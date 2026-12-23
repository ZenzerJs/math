import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_3_2_0_0_2_0
import Fano2437_7_0_3_2_0_0_2_1
import Fano2437_7_0_3_2_0_0_2_2
import Fano2437_7_0_3_2_0_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_2_0_0_2 : CutState := ⟨13,[6176,9217,4609,1552,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,2066,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,1060,8228]),(false,[196]),(false,[208,2128,4176]),(false,[224,1120,8288])],1,10⟩
theorem w2437_kids_7_0_3_2_0_0_2 : frontier 4 1 w2437_state_7_0_3_2_0_0_2 = [w2437_state_7_0_3_2_0_0_2_0,w2437_state_7_0_3_2_0_0_2_1,w2437_state_7_0_3_2_0_0_2_2,w2437_state_7_0_3_2_0_0_2_3] := by decide +kernel
theorem w2437_closed_7_0_3_2_0_0_2 : cutEval 4 w2437_state_7_0_3_2_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_3_2_0_0_2]
  simp [w2437_closed_7_0_3_2_0_0_2_0,w2437_closed_7_0_3_2_0_0_2_1,w2437_closed_7_0_3_2_0_0_2_2,w2437_closed_7_0_3_2_0_0_2_3]
#print axioms w2437_closed_7_0_3_2_0_0_2
end ShanDenseSearch
