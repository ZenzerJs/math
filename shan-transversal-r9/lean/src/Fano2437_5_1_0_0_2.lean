import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_0_0_2 : CutState := ⟨15,[8712,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_5_1_0_0_2 : frontier 4 4 w2437_state_5_1_0_0_2 = [] := by decide +kernel
theorem w2437_closed_5_1_0_0_2 : cutEval 4 w2437_state_5_1_0_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_0_0_2]
  rfl
#print axioms w2437_closed_5_1_0_0_2
end ShanDenseSearch
