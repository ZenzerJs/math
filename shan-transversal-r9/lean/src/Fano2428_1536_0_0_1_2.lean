import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_1536_0_0_1_2_0
import Fano2428_1536_0_0_1_2_1
import Fano2428_1536_0_0_1_2_2
import Fano2428_1536_0_0_1_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_1_2 : CutState := ⟨19,[4624,2564,8450,2305,7,56,896,3200,12416,5376],[(true,[8705,8712,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6152,6176]),(true,[10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,8260]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,10⟩
theorem w2428_kids_1536_0_0_1_2 : frontier 4 1 w2428_state_1536_0_0_1_2 = [w2428_state_1536_0_0_1_2_0,w2428_state_1536_0_0_1_2_1,w2428_state_1536_0_0_1_2_2,w2428_state_1536_0_0_1_2_3] := by decide +kernel
theorem w2428_closed_1536_0_0_1_2 : cutEval 4 w2428_state_1536_0_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2428_kids_1536_0_0_1_2]
  simp [w2428_closed_1536_0_0_1_2_0,w2428_closed_1536_0_0_1_2_1,w2428_closed_1536_0_0_1_2_2,w2428_closed_1536_0_0_1_2_3]
#print axioms w2428_closed_1536_0_0_1_2
end ShanDenseSearch
