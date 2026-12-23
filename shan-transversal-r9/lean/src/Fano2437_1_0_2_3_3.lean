import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_3_3 : CutState := ⟨15,[8712,2592,1552,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120,8288])],3,10⟩
theorem w2437_empty_1_0_2_3_3 : frontier 4 3 w2437_state_1_0_2_3_3 = [] := by decide +kernel
theorem w2437_closed_1_0_2_3_3 : cutEval 4 w2437_state_1_0_2_3_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_0_2_3_3]
  rfl
#print axioms w2437_closed_1_0_2_3_3
end ShanDenseSearch
