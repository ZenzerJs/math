import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_1_2_1_0
import Fano2428_2560_0_1_2_1_1
import Fano2428_2560_0_1_2_1_2
import Fano2428_2560_0_1_2_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_2_1 : CutState := ⟨19,[4610,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
theorem w2428_kids_2560_0_1_2_1 : frontier 4 1 w2428_state_2560_0_1_2_1 = [w2428_state_2560_0_1_2_1_0,w2428_state_2560_0_1_2_1_1,w2428_state_2560_0_1_2_1_2,w2428_state_2560_0_1_2_1_3] := by decide +kernel
theorem w2428_closed_2560_0_1_2_1 : cutEval 4 w2428_state_2560_0_1_2_1 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_1_2_1]
  simp [w2428_closed_2560_0_1_2_1_0,w2428_closed_2560_0_1_2_1_1,w2428_closed_2560_0_1_2_1_2,w2428_closed_2560_0_1_2_1_3]
#print axioms w2428_closed_2560_0_1_2_1
end ShanDenseSearch
