import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_2_0_0 : CutState := ⟨14,[9217,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10242,10244,10272]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[592,2128,4176]),(false,[2144])],2,10⟩
theorem w2437_empty_6_0_3_2_0_0 : frontier 4 3 w2437_state_6_0_3_2_0_0 = [] := by decide +kernel
theorem w2437_closed_6_0_3_2_0_0 : cutEval 4 w2437_state_6_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_0_3_2_0_0]
  rfl
#print axioms w2437_closed_6_0_3_2_0_0
end ShanDenseSearch
