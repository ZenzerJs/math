import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_1_1_2_1_0_2_1_0
import Fano2428_2560_0_1_1_2_1_0_2_1_1
import Fano2428_2560_0_1_1_2_1_0_2_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_2_1_0_2_1 : CutState := ⟨15,[10256,6176,9217,8706,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(false,[137,4105]),(false,[145,529,4113]),(false,[161,545]),(false,[577]),(false,[138,2058,4106]),(false,[146,274,1042,4114]),(false,[162,290,1058]),(false,[]),(false,[140,2060]),(false,[148,276,1044]),(false,[164,292,1060,8228]),(false,[8260]),(false,[2120]),(false,[]),(false,[8288])],0,10⟩
theorem w2428_kids_2560_0_1_1_2_1_0_2_1 : frontier 4 1 w2428_state_2560_0_1_1_2_1_0_2_1 = [w2428_state_2560_0_1_1_2_1_0_2_1_0,w2428_state_2560_0_1_1_2_1_0_2_1_1,w2428_state_2560_0_1_1_2_1_0_2_1_2] := by decide +kernel
theorem w2428_closed_2560_0_1_1_2_1_0_2_1 : cutEval 4 w2428_state_2560_0_1_1_2_1_0_2_1 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_1_1_2_1_0_2_1]
  simp [w2428_closed_2560_0_1_1_2_1_0_2_1_0,w2428_closed_2560_0_1_1_2_1_0_2_1_1,w2428_closed_2560_0_1_1_2_1_0_2_1_2]
#print axioms w2428_closed_2560_0_1_1_2_1_0_2_1
end ShanDenseSearch
