import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_1_2_0_0
import Fano2437_7_1_2_0_1
import Fano2437_7_1_2_0_2
import Fano2437_7_1_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_0 : CutState := ⟨16,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,10⟩
theorem w2437_kids_7_1_2_0 : frontier 4 1 w2437_state_7_1_2_0 = [w2437_state_7_1_2_0_0,w2437_state_7_1_2_0_1,w2437_state_7_1_2_0_2,w2437_state_7_1_2_0_3] := by decide +kernel
theorem w2437_closed_7_1_2_0 : cutEval 4 w2437_state_7_1_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_1_2_0]
  simp [w2437_closed_7_1_2_0_0,w2437_closed_7_1_2_0_1,w2437_closed_7_1_2_0_2,w2437_closed_7_1_2_0_3]
#print axioms w2437_closed_7_1_2_0
end ShanDenseSearch
