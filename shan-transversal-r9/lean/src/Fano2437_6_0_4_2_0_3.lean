import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_2_0_3 : CutState := ⟨14,[9224,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[608])],2,10⟩
theorem w2437_empty_6_0_4_2_0_3 : frontier 4 3 w2437_state_6_0_4_2_0_3 = [] := by decide +kernel
theorem w2437_closed_6_0_4_2_0_3 : cutEval 4 w2437_state_6_0_4_2_0_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_0_4_2_0_3]
  rfl
#print axioms w2437_closed_6_0_4_2_0_3
end ShanDenseSearch
