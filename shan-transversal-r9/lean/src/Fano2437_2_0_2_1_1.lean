import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_1_1_0
import Fano2437_2_0_2_1_1_1
import Fano2437_2_0_2_1_1_2
import Fano2437_2_0_2_1_1_3
import Fano2437_2_0_2_1_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_1 : CutState := ⟨15,[8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_kids_2_0_2_1_1 : frontier 4 1 w2437_state_2_0_2_1_1 = [w2437_state_2_0_2_1_1_0,w2437_state_2_0_2_1_1_1,w2437_state_2_0_2_1_1_2,w2437_state_2_0_2_1_1_3,w2437_state_2_0_2_1_1_4] := by decide +kernel
theorem w2437_closed_2_0_2_1_1 : cutEval 4 w2437_state_2_0_2_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_1_1]
  simp [w2437_closed_2_0_2_1_1_0,w2437_closed_2_0_2_1_1_1,w2437_closed_2_0_2_1_1_2,w2437_closed_2_0_2_1_1_3,w2437_closed_2_0_2_1_1_4]
#print axioms w2437_closed_2_0_2_1_1
end ShanDenseSearch
