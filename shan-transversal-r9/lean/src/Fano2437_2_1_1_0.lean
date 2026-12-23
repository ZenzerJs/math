import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_1_0_0
import Fano2437_2_1_1_0_1
import Fano2437_2_1_1_0_2
import Fano2437_2_1_1_0_3
import Fano2437_2_1_1_0_4
import Fano2437_2_1_1_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_1_0 : CutState := ⟨16,[4612,8452,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9218,9224]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,1036,2060]),(false,[148,2068]),(false,[164,2084]),(false,[196,2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,10⟩
theorem w2437_kids_2_1_1_0 : frontier 4 1 w2437_state_2_1_1_0 = [w2437_state_2_1_1_0_0,w2437_state_2_1_1_0_1,w2437_state_2_1_1_0_2,w2437_state_2_1_1_0_3,w2437_state_2_1_1_0_4,w2437_state_2_1_1_0_5] := by decide +kernel
theorem w2437_closed_2_1_1_0 : cutEval 4 w2437_state_2_1_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_1_0]
  simp [w2437_closed_2_1_1_0_0,w2437_closed_2_1_1_0_1,w2437_closed_2_1_1_0_2,w2437_closed_2_1_1_0_3,w2437_closed_2_1_1_0_4,w2437_closed_2_1_1_0_5]
#print axioms w2437_closed_2_1_1_0
end ShanDenseSearch
