import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_1_2_1_0
import Fano2437_1_0_1_2_1_1
import Fano2437_1_0_1_2_1_2
import Fano2437_1_0_1_2_1_3
import Fano2437_1_0_1_2_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_2_1 : CutState := ⟨15,[8706,2576,1544,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104,4176,8272]),(false,[608,4192])],3,10⟩
theorem w2437_kids_1_0_1_2_1 : frontier 4 1 w2437_state_1_0_1_2_1 = [w2437_state_1_0_1_2_1_0,w2437_state_1_0_1_2_1_1,w2437_state_1_0_1_2_1_2,w2437_state_1_0_1_2_1_3,w2437_state_1_0_1_2_1_4] := by decide +kernel
theorem w2437_closed_1_0_1_2_1 : cutEval 4 w2437_state_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_1_2_1]
  simp [w2437_closed_1_0_1_2_1_0,w2437_closed_1_0_1_2_1_1,w2437_closed_1_0_1_2_1_2,w2437_closed_1_0_1_2_1_3,w2437_closed_1_0_1_2_1_4]
#print axioms w2437_closed_1_0_1_2_1
end ShanDenseSearch
