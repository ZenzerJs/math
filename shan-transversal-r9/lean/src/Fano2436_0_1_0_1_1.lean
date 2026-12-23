import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_0_1_1 : CutState := ⟨14,[4624,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem w2436_frontier_0_1_0_1_1 : frontier 4 5 w2436_state_0_1_0_1_1 = [] := by decide +kernel
theorem w2436_closed_0_1_0_1_1 : cutEval 4 w2436_state_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_1_0_1_1]
  rfl
#print axioms w2436_closed_0_1_0_1_1
end ShanDenseSearch
