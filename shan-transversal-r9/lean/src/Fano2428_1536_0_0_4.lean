import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_1536_0_0_4_0
import Fano2428_1536_0_0_4_1
import Fano2428_1536_0_0_4_2
import Fano2428_1536_0_0_4_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_4 : CutState := ⟨20,[2592,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4624]),(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10244,10248,10256]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,8260]),(false,[584,2120,4168]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,10⟩
theorem w2428_kids_1536_0_0_4 : frontier 4 1 w2428_state_1536_0_0_4 = [w2428_state_1536_0_0_4_0,w2428_state_1536_0_0_4_1,w2428_state_1536_0_0_4_2,w2428_state_1536_0_0_4_3] := by decide +kernel
theorem w2428_closed_1536_0_0_4 : cutEval 4 w2428_state_1536_0_0_4 = false := by
  rw [← frontier_correct 4 1,w2428_kids_1536_0_0_4]
  simp [w2428_closed_1536_0_0_4_0,w2428_closed_1536_0_0_4_1,w2428_closed_1536_0_0_4_2,w2428_closed_1536_0_0_4_3]
#print axioms w2428_closed_1536_0_0_4
end ShanDenseSearch
