import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_0_1_3_0
import Fano2528_1536_0_0_1_3_1
import Fano2528_1536_0_0_1_3_2
import Fano2528_1536_0_0_1_3_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_1_3 : CutState := ⟨19,[4640,2564,8450,2305,7,56,896,3200,12416,5376],[(true,[8705,8712,8720]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6152,6160]),(true,[10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[200,584,1096,2120,4168]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem w2528_kids_1536_0_0_1_3 : frontier 4 1 w2528_state_1536_0_0_1_3 = [w2528_state_1536_0_0_1_3_0,w2528_state_1536_0_0_1_3_1,w2528_state_1536_0_0_1_3_2,w2528_state_1536_0_0_1_3_3] := by decide +kernel
theorem w2528_closed_1536_0_0_1_3 : cutEval 4 w2528_state_1536_0_0_1_3 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_0_1_3]
  simp [w2528_closed_1536_0_0_1_3_0,w2528_closed_1536_0_0_1_3_1,w2528_closed_1536_0_0_1_3_2,w2528_closed_1536_0_0_1_3_3]
#print axioms w2528_closed_1536_0_0_1_3
end ShanDenseSearch
