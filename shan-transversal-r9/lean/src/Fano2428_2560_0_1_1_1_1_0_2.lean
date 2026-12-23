import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_1_1_1_1_0_2_0
import Fano2428_2560_0_1_1_1_1_0_2_1
import Fano2428_2560_0_1_1_1_1_0_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_1_1_0_2 : CutState := ⟨16,[6176,9217,8708,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[10242,10256]),(false,[137,4105]),(false,[145,529,4113]),(false,[161,545]),(false,[577]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060]),(false,[]),(false,[200,2120,4168]),(false,[]),(false,[224,1120,8288])],1,10⟩
theorem w2428_kids_2560_0_1_1_1_1_0_2 : frontier 4 1 w2428_state_2560_0_1_1_1_1_0_2 = [w2428_state_2560_0_1_1_1_1_0_2_0,w2428_state_2560_0_1_1_1_1_0_2_1,w2428_state_2560_0_1_1_1_1_0_2_2] := by decide +kernel
theorem w2428_closed_2560_0_1_1_1_1_0_2 : cutEval 4 w2428_state_2560_0_1_1_1_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_1_1_1_1_0_2]
  simp [w2428_closed_2560_0_1_1_1_1_0_2_0,w2428_closed_2560_0_1_1_1_1_0_2_1,w2428_closed_2560_0_1_1_1_1_0_2_2]
#print axioms w2428_closed_2560_0_1_1_1_1_0_2
end ShanDenseSearch
