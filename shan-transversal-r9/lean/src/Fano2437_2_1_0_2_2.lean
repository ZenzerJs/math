import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_0_2_2 : CutState := ⟨15,[8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9232]),(true,[6145,6148,6152,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608,1120])],3,10⟩
theorem w2437_empty_2_1_0_2_2 : frontier 4 4 w2437_state_2_1_0_2_2 = [] := by decide +kernel
theorem w2437_closed_2_1_0_2_2 : cutEval 4 w2437_state_2_1_0_2_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_0_2_2]
  rfl
#print axioms w2437_closed_2_1_0_2_2
end ShanDenseSearch
