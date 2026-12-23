import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_4_0_1 : CutState := ⟨18,[8708,4610,2592,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6148,6152,6160]),(true,[10248,10256]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,4132]),(false,[]),(false,[584,2120,4168]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem w2528_empty_1536_0_0_4_0_1 : frontier 4 1 w2528_state_1536_0_0_4_0_1 = [] := by decide +kernel
theorem w2528_closed_1536_0_0_4_0_1 : cutEval 4 w2528_state_1536_0_0_4_0_1 = false := by
  rw [← frontier_correct 4 1,w2528_empty_1536_0_0_4_0_1]
  rfl
#print axioms w2528_closed_1536_0_0_4_0_1
end ShanDenseSearch
