import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_1536_0_1_0
import Fano2428_1536_0_1_1
import Fano2428_1536_0_1_2
import Fano2428_1536_0_1_3
import Fano2428_1536_0_1_4
import Fano2428_1536_0_1_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_1 : CutState := ⟨21,[8456,2305,7,56,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[137,521,1033,4105]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,10⟩
theorem w2428_kids_1536_0_1 : frontier 4 1 w2428_state_1536_0_1 = [w2428_state_1536_0_1_0,w2428_state_1536_0_1_1,w2428_state_1536_0_1_2,w2428_state_1536_0_1_3,w2428_state_1536_0_1_4,w2428_state_1536_0_1_5] := by decide +kernel
theorem w2428_closed_1536_0_1 : cutEval 4 w2428_state_1536_0_1 = false := by
  rw [← frontier_correct 4 1,w2428_kids_1536_0_1]
  simp [w2428_closed_1536_0_1_0,w2428_closed_1536_0_1_1,w2428_closed_1536_0_1_2,w2428_closed_1536_0_1_3,w2428_closed_1536_0_1_4,w2428_closed_1536_0_1_5]
#print axioms w2428_closed_1536_0_1
end ShanDenseSearch
