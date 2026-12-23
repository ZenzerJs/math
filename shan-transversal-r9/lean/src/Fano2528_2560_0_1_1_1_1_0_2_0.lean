import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_1_1_0_2_0 : CutState := ⟨15,[10242,6176,9217,8708,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(false,[137,4105]),(false,[145,529,4113]),(false,[161,545]),(false,[]),(false,[138]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060]),(false,[]),(false,[200,2120,4168]),(false,[]),(false,[224,1120,8288])],0,11⟩
theorem w2528_empty_2560_0_1_1_1_1_0_2_0 : frontier 4 1 w2528_state_2560_0_1_1_1_1_0_2_0 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_1_1_1_0_2_0 : cutEval 4 w2528_state_2560_0_1_1_1_1_0_2_0 = false := by
  rw [← frontier_correct 4 1,w2528_empty_2560_0_1_1_1_1_0_2_0]
  rfl
#print axioms w2528_closed_2560_0_1_1_1_1_0_2_0
end ShanDenseSearch
