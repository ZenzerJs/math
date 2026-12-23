import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_0_0_3_0
import Fano2428_2560_0_0_0_3_1
import Fano2428_2560_0_0_0_3_2
import Fano2428_2560_0_0_0_3_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_0_3 : CutState := ⟨19,[4640,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9220,9224,9232,9248]),(true,[6146,6152,6160]),(true,[10244,10248,10256,10272]),(false,[137,4105,8201]),(false,[145,4113,8209]),(false,[161,8225]),(false,[193,8257]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,2084,8228]),(false,[]),(false,[200,584,1096,2120,4168]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,10⟩
theorem w2428_kids_2560_0_0_0_3 : frontier 4 1 w2428_state_2560_0_0_0_3 = [w2428_state_2560_0_0_0_3_0,w2428_state_2560_0_0_0_3_1,w2428_state_2560_0_0_0_3_2,w2428_state_2560_0_0_0_3_3] := by decide +kernel
theorem w2428_closed_2560_0_0_0_3 : cutEval 4 w2428_state_2560_0_0_0_3 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_0_0_3]
  simp [w2428_closed_2560_0_0_0_3_0,w2428_closed_2560_0_0_0_3_1,w2428_closed_2560_0_0_0_3_2,w2428_closed_2560_0_0_0_3_3]
#print axioms w2428_closed_2560_0_0_0_3
end ShanDenseSearch
