import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_1536_0_0_4_0_0
import Fano2428_1536_0_0_4_0_1
import Fano2428_1536_0_0_4_0_2
import Fano2428_1536_0_0_4_0_3
import Fano2428_1536_0_0_4_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_4_0 : CutState := ⟨19,[4610,2592,8450,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9224,9232,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10256]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,1089]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,2114]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[]),(false,[584,2120,4168]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,10⟩
theorem w2428_kids_1536_0_0_4_0 : frontier 4 1 w2428_state_1536_0_0_4_0 = [w2428_state_1536_0_0_4_0_0,w2428_state_1536_0_0_4_0_1,w2428_state_1536_0_0_4_0_2,w2428_state_1536_0_0_4_0_3,w2428_state_1536_0_0_4_0_4] := by decide +kernel
theorem w2428_closed_1536_0_0_4_0 : cutEval 4 w2428_state_1536_0_0_4_0 = false := by
  rw [← frontier_correct 4 1,w2428_kids_1536_0_0_4_0]
  simp [w2428_closed_1536_0_0_4_0_0,w2428_closed_1536_0_0_4_0_1,w2428_closed_1536_0_0_4_0_2,w2428_closed_1536_0_0_4_0_3,w2428_closed_1536_0_0_4_0_4]
#print axioms w2428_closed_1536_0_0_4_0
end ShanDenseSearch
