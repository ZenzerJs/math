import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_1_2_1_1_0
import Fano2437_7_1_2_1_1_1
import Fano2437_7_1_2_1_1_2
import Fano2437_7_1_2_1_1_3
import Fano2437_7_1_2_1_1_4
import Fano2437_7_1_2_1_1_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1 : CutState := ⟨15,[4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
theorem w2437_kids_7_1_2_1_1 : frontier 4 1 w2437_state_7_1_2_1_1 = [w2437_state_7_1_2_1_1_0,w2437_state_7_1_2_1_1_1,w2437_state_7_1_2_1_1_2,w2437_state_7_1_2_1_1_3,w2437_state_7_1_2_1_1_4,w2437_state_7_1_2_1_1_5] := by decide +kernel
theorem w2437_closed_7_1_2_1_1 : cutEval 4 w2437_state_7_1_2_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_1_2_1_1]
  simp [w2437_closed_7_1_2_1_1_0,w2437_closed_7_1_2_1_1_1,w2437_closed_7_1_2_1_1_2,w2437_closed_7_1_2_1_1_3,w2437_closed_7_1_2_1_1_4,w2437_closed_7_1_2_1_1_5]
#print axioms w2437_closed_7_1_2_1_1
end ShanDenseSearch
