import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_1_1_2_1_0_0
import Fano2428_2560_0_1_1_2_1_0_1
import Fano2428_2560_0_1_1_2_1_0_2
import Fano2428_2560_0_1_1_2_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_2_1_0 : CutState := ⟨17,[9217,8706,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[137,4105]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[577]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,10⟩
theorem w2428_kids_2560_0_1_1_2_1_0 : frontier 4 1 w2428_state_2560_0_1_1_2_1_0 = [w2428_state_2560_0_1_1_2_1_0_0,w2428_state_2560_0_1_1_2_1_0_1,w2428_state_2560_0_1_1_2_1_0_2,w2428_state_2560_0_1_1_2_1_0_3] := by decide +kernel
theorem w2428_closed_2560_0_1_1_2_1_0 : cutEval 4 w2428_state_2560_0_1_1_2_1_0 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_1_1_2_1_0]
  simp [w2428_closed_2560_0_1_1_2_1_0_0,w2428_closed_2560_0_1_1_2_1_0_1,w2428_closed_2560_0_1_1_2_1_0_2,w2428_closed_2560_0_1_1_2_1_0_3]
#print axioms w2428_closed_2560_0_1_1_2_1_0
end ShanDenseSearch
