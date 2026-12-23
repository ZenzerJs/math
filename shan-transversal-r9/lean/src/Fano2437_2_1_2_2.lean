import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_2_2_0
import Fano2437_2_1_2_2_1
import Fano2437_2_1_2_2_2
import Fano2437_2_1_2_2_3
import Fano2437_2_1_2_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_2 : CutState := ⟨16,[4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9218,9220]),(true,[6145,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,10⟩
theorem w2437_kids_2_1_2_2 : frontier 4 1 w2437_state_2_1_2_2 = [w2437_state_2_1_2_2_0,w2437_state_2_1_2_2_1,w2437_state_2_1_2_2_2,w2437_state_2_1_2_2_3,w2437_state_2_1_2_2_4] := by decide +kernel
theorem w2437_closed_2_1_2_2 : cutEval 4 w2437_state_2_1_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_2_2]
  simp [w2437_closed_2_1_2_2_0,w2437_closed_2_1_2_2_1,w2437_closed_2_1_2_2_2,w2437_closed_2_1_2_2_3,w2437_closed_2_1_2_2_4]
#print axioms w2437_closed_2_1_2_2
end ShanDenseSearch
