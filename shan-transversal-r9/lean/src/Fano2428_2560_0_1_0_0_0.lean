import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_0_0_0 : CutState := ⟨18,[8708,4610,1537,8456,2305,7,56,896,3200,12416,5376],[(true,[9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[137,4105]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[4164]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2428_empty_2560_0_1_0_0_0 : frontier 4 3 w2428_state_2560_0_1_0_0_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_0_0_0 : cutEval 4 w2428_state_2560_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 3,w2428_empty_2560_0_1_0_0_0]
  rfl
#print axioms w2428_closed_2560_0_1_0_0_0
end ShanDenseSearch
