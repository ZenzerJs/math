import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_0_0_0
import Fano2528_2560_0_0_0_1
import Fano2528_2560_0_0_0_2
import Fano2528_2560_0_0_0_3
import Fano2528_2560_0_0_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_0 : CutState := ⟨20,[1537,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4624,4640]),(true,[8708,8712,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[137,4105,8201]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[193,8257]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[200,328,584,1096,2120,4168,8264]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem w2528_kids_2560_0_0_0 : frontier 4 1 w2528_state_2560_0_0_0 = [w2528_state_2560_0_0_0_0,w2528_state_2560_0_0_0_1,w2528_state_2560_0_0_0_2,w2528_state_2560_0_0_0_3,w2528_state_2560_0_0_0_4] := by decide +kernel
theorem w2528_closed_2560_0_0_0 : cutEval 4 w2528_state_2560_0_0_0 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_0_0]
  simp [w2528_closed_2560_0_0_0_0,w2528_closed_2560_0_0_0_1,w2528_closed_2560_0_0_0_2,w2528_closed_2560_0_0_0_3,w2528_closed_2560_0_0_0_4]
#print axioms w2528_closed_2560_0_0_0
end ShanDenseSearch
