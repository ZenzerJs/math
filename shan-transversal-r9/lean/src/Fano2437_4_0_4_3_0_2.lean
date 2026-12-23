import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_4_3_0_2_0
import Fano2437_4_0_4_3_0_2_1
import Fano2437_4_0_4_3_0_2_2
import Fano2437_4_0_4_3_0_2_3
import Fano2437_4_0_4_3_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_3_0_2 : CutState := ⟨14,[8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],2,10⟩
theorem w2437_kids_4_0_4_3_0_2 : frontier 4 1 w2437_state_4_0_4_3_0_2 = [w2437_state_4_0_4_3_0_2_0,w2437_state_4_0_4_3_0_2_1,w2437_state_4_0_4_3_0_2_2,w2437_state_4_0_4_3_0_2_3,w2437_state_4_0_4_3_0_2_4] := by decide +kernel
theorem w2437_closed_4_0_4_3_0_2 : cutEval 4 w2437_state_4_0_4_3_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_4_3_0_2]
  simp [w2437_closed_4_0_4_3_0_2_0,w2437_closed_4_0_4_3_0_2_1,w2437_closed_4_0_4_3_0_2_2,w2437_closed_4_0_4_3_0_2_3,w2437_closed_4_0_4_3_0_2_4]
#print axioms w2437_closed_4_0_4_3_0_2
end ShanDenseSearch
