import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0
import Fano2528_2560_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560 : CutState := ⟨23,[7,56,896,3200,12416,5376],[(true,[2305]),(true,[8450,8456]),(true,[1537,1538,1540,1544,1552,1568]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6145,6146,6148,6152,6160,6176]),(true,[10241,10242,10244,10248,10256,10272]),(false,[137,265,521,1033,2057,4105,8201]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[193,321,577,1089,2113,4161,8257]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,578,1090,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,580,1092,2116,4164,8260]),(false,[200,328,584,1096,2120,4168,8264]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],8,11⟩
theorem w2528_kids_2560 : frontier 4 1 w2528_state_2560 = [w2528_state_2560_0,w2528_state_2560_1] := by decide +kernel
theorem w2528_closed_2560 : cutEval 4 w2528_state_2560 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560]
  simp [w2528_closed_2560_0,w2528_closed_2560_1]
theorem w2528_root_2560 : cutEval 4 (canonStateU2W8 25 2560) = false := by
  have e : canonStateU2W8 25 2560 = w2528_state_2560 := by decide +kernel
  rw [e]; exact w2528_closed_2560
#print axioms w2528_root_2560
#print axioms w2528_closed_2560
end ShanDenseSearch
