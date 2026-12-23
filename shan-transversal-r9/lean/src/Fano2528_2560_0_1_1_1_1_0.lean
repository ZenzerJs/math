import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_1_1_1_1_0_0
import Fano2528_2560_0_1_1_1_1_0_1
import Fano2528_2560_0_1_1_1_1_0_2
import Fano2528_2560_0_1_1_1_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_1_1_0 : CutState := ⟨17,[9217,8708,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[137,4105]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[577]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem w2528_kids_2560_0_1_1_1_1_0 : frontier 4 1 w2528_state_2560_0_1_1_1_1_0 = [w2528_state_2560_0_1_1_1_1_0_0,w2528_state_2560_0_1_1_1_1_0_1,w2528_state_2560_0_1_1_1_1_0_2,w2528_state_2560_0_1_1_1_1_0_3] := by decide +kernel
theorem w2528_closed_2560_0_1_1_1_1_0 : cutEval 4 w2528_state_2560_0_1_1_1_1_0 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_1_1_1_1_0]
  simp [w2528_closed_2560_0_1_1_1_1_0_0,w2528_closed_2560_0_1_1_1_1_0_1,w2528_closed_2560_0_1_1_1_1_0_2,w2528_closed_2560_0_1_1_1_1_0_3]
#print axioms w2528_closed_2560_0_1_1_1_1_0
end ShanDenseSearch
