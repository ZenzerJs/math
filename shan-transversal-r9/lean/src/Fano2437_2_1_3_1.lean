import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_3_1_0
import Fano2437_2_1_3_1_1
import Fano2437_2_1_3_1_2
import Fano2437_2_1_3_1_3
import Fano2437_2_1_3_1_4
import Fano2437_2_1_3_1_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_3_1 : CutState := ⟨16,[4624,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9224]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],4,10⟩
theorem w2437_kids_2_1_3_1 : frontier 4 1 w2437_state_2_1_3_1 = [w2437_state_2_1_3_1_0,w2437_state_2_1_3_1_1,w2437_state_2_1_3_1_2,w2437_state_2_1_3_1_3,w2437_state_2_1_3_1_4,w2437_state_2_1_3_1_5] := by decide +kernel
theorem w2437_closed_2_1_3_1 : cutEval 4 w2437_state_2_1_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_3_1]
  simp [w2437_closed_2_1_3_1_0,w2437_closed_2_1_3_1_1,w2437_closed_2_1_3_1_2,w2437_closed_2_1_3_1_3,w2437_closed_2_1_3_1_4,w2437_closed_2_1_3_1_5]
#print axioms w2437_closed_2_1_3_1
end ShanDenseSearch
