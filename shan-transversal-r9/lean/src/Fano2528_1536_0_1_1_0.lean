import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_1_1_0_0
import Fano2528_1536_0_1_1_0_1
import Fano2528_1536_0_1_1_0_2
import Fano2528_1536_0_1_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_1_0 : CutState := ⟨19,[4609,2564,8456,2305,7,56,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[137,1033]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem w2528_kids_1536_0_1_1_0 : frontier 4 1 w2528_state_1536_0_1_1_0 = [w2528_state_1536_0_1_1_0_0,w2528_state_1536_0_1_1_0_1,w2528_state_1536_0_1_1_0_2,w2528_state_1536_0_1_1_0_3] := by decide +kernel
theorem w2528_closed_1536_0_1_1_0 : cutEval 4 w2528_state_1536_0_1_1_0 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_1_1_0]
  simp [w2528_closed_1536_0_1_1_0_0,w2528_closed_1536_0_1_1_0_1,w2528_closed_1536_0_1_1_0_2,w2528_closed_1536_0_1_1_0_3]
#print axioms w2528_closed_1536_0_1_1_0
end ShanDenseSearch
