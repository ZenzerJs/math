import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_1_4_1_1 : CutState := ⟨18,[8708,4610,2592,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10242,10256]),(false,[137,521,1033,4105]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[577,1089]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,4132]),(false,[2116,4164]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],3,10⟩
theorem w2428_empty_1536_0_1_4_1_1 : frontier 4 4 w2428_state_1536_0_1_4_1_1 = [] := by decide +kernel
theorem w2428_closed_1536_0_1_4_1_1 : cutEval 4 w2428_state_1536_0_1_4_1_1 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_1_4_1_1]
  rfl
#print axioms w2428_closed_1536_0_1_4_1_1
end ShanDenseSearch
