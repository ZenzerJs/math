import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_0_0_2_0
import Fano2528_2560_0_0_0_2_1
import Fano2528_2560_0_0_0_2_2
import Fano2528_2560_0_0_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_0_2 : CutState := ⟨19,[4624,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9220,9224,9232,9248]),(true,[6146,6152,6176]),(true,[10244,10248,10256,10272]),(false,[137,4105,8201]),(false,[145,8209]),(false,[161,4129,8225]),(false,[193,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066]),(false,[162,546,1058,2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem w2528_kids_2560_0_0_0_2 : frontier 4 1 w2528_state_2560_0_0_0_2 = [w2528_state_2560_0_0_0_2_0,w2528_state_2560_0_0_0_2_1,w2528_state_2560_0_0_0_2_2,w2528_state_2560_0_0_0_2_3] := by decide +kernel
theorem w2528_closed_2560_0_0_0_2 : cutEval 4 w2528_state_2560_0_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_0_0_2]
  simp [w2528_closed_2560_0_0_0_2_0,w2528_closed_2560_0_0_0_2_1,w2528_closed_2560_0_0_0_2_2,w2528_closed_2560_0_0_0_2_3]
#print axioms w2528_closed_2560_0_0_0_2
end ShanDenseSearch
