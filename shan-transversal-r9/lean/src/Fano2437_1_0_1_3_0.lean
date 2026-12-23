import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3_0 : CutState := ⟨15,[8705,2592,1544,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,268,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[592,4176]),(false,[224,1120,4192,8288])],3,10⟩
theorem w2437_empty_1_0_1_3_0 : frontier 4 4 w2437_state_1_0_1_3_0 = [] := by decide +kernel
theorem w2437_closed_1_0_1_3_0 : cutEval 4 w2437_state_1_0_1_3_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_1_3_0]
  rfl
#print axioms w2437_closed_1_0_1_3_0
end ShanDenseSearch
