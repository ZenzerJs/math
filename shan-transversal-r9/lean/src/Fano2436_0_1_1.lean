import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_1_1_0
import Fano2436_0_1_1_1
import Fano2436_0_1_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_1 : CutState := ⟨16,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem w2436_frontier_0_1_1 : frontier 4 1 w2436_state_0_1_1 = [w2436_state_0_1_1_0, w2436_state_0_1_1_1, w2436_state_0_1_1_2] := by decide +kernel
theorem w2436_closed_0_1_1 : cutEval 4 w2436_state_0_1_1 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_1_1]
  simp [w2436_closed_0_1_1_0, w2436_closed_0_1_1_1, w2436_closed_0_1_1_2]
#print axioms w2436_closed_0_1_1
end ShanDenseSearch
