import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_0_0_0 : CutState := ⟨18,[8708,4610,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[9224,9232,9248]),(true,[6152,6160,6176]),(true,[10248,10256,10272]),(false,[137,4105,8201]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,1058,2082]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[]),(false,[200,328,584,1096,2120,4168,8264]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem w2528_empty_2560_0_0_0_0_0 : frontier 4 1 w2528_state_2560_0_0_0_0_0 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_0_0_0 : cutEval 4 w2528_state_2560_0_0_0_0_0 = false := by
  rw [← frontier_correct 4 1,w2528_empty_2560_0_0_0_0_0]
  rfl
#print axioms w2528_closed_2560_0_0_0_0_0
end ShanDenseSearch
