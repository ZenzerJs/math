import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_2_0_3 : CutState := ⟨14,[9224,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592]),(false,[])],2,10⟩
theorem w2437_empty_6_0_3_2_0_3 : frontier 4 3 w2437_state_6_0_3_2_0_3 = [] := by decide +kernel
theorem w2437_closed_6_0_3_2_0_3 : cutEval 4 w2437_state_6_0_3_2_0_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_0_3_2_0_3]
  rfl
#print axioms w2437_closed_6_0_3_2_0_3
end ShanDenseSearch
