import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_1_1_2_1_0_2_0
import Fano2528_2560_0_1_1_2_1_0_2_1
import Fano2528_2560_0_1_1_2_1_0_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_2_1_0_2 : CutState := ⟨16,[6176,9217,8706,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[10244,10256]),(false,[137,4105]),(false,[145,529,4113]),(false,[161,545]),(false,[577]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058]),(false,[]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[200,2120,4168]),(false,[]),(false,[224,1120,8288])],1,11⟩
theorem w2528_kids_2560_0_1_1_2_1_0_2 : frontier 4 1 w2528_state_2560_0_1_1_2_1_0_2 = [w2528_state_2560_0_1_1_2_1_0_2_0,w2528_state_2560_0_1_1_2_1_0_2_1,w2528_state_2560_0_1_1_2_1_0_2_2] := by decide +kernel
theorem w2528_closed_2560_0_1_1_2_1_0_2 : cutEval 4 w2528_state_2560_0_1_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_1_1_2_1_0_2]
  simp [w2528_closed_2560_0_1_1_2_1_0_2_0,w2528_closed_2560_0_1_1_2_1_0_2_1,w2528_closed_2560_0_1_1_2_1_0_2_2]
#print axioms w2528_closed_2560_0_1_1_2_1_0_2
end ShanDenseSearch
