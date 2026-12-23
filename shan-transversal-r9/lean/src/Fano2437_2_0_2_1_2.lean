import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_1_2_0
import Fano2437_2_0_2_1_2_1
import Fano2437_2_0_2_1_2_2
import Fano2437_2_0_2_1_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_2 : CutState := ⟨15,[8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],3,10⟩
theorem w2437_kids_2_0_2_1_2 : frontier 4 1 w2437_state_2_0_2_1_2 = [w2437_state_2_0_2_1_2_0,w2437_state_2_0_2_1_2_1,w2437_state_2_0_2_1_2_2,w2437_state_2_0_2_1_2_3] := by decide +kernel
theorem w2437_closed_2_0_2_1_2 : cutEval 4 w2437_state_2_0_2_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_1_2]
  simp [w2437_closed_2_0_2_1_2_0,w2437_closed_2_0_2_1_2_1,w2437_closed_2_0_2_1_2_2,w2437_closed_2_0_2_1_2_3]
#print axioms w2437_closed_2_0_2_1_2
end ShanDenseSearch
