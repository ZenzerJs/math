import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_1_4_0
import Fano2436_0_1_4_1
import Fano2436_0_1_4_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_4 : CutState := ⟨16,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem w2436_frontier_0_1_4 : frontier 4 1 w2436_state_0_1_4 = [w2436_state_0_1_4_0, w2436_state_0_1_4_1, w2436_state_0_1_4_2] := by decide +kernel
theorem w2436_closed_0_1_4 : cutEval 4 w2436_state_0_1_4 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_1_4]
  simp [w2436_closed_0_1_4_0, w2436_closed_0_1_4_1, w2436_closed_0_1_4_2]
#print axioms w2436_closed_0_1_4
end ShanDenseSearch
