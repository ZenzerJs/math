import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_2_3_3 : CutState := ⟨14,[9224,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],2,10⟩
theorem w2437_empty_5_0_4_2_3_3 : frontier 4 5 w2437_state_5_0_4_2_3_3 = [] := by decide +kernel
theorem w2437_closed_5_0_4_2_3_3 : cutEval 4 w2437_state_5_0_4_2_3_3 = false := by
  rw [← frontier_correct 4 5,w2437_empty_5_0_4_2_3_3]
  rfl
#print axioms w2437_closed_5_0_4_2_3_3
end ShanDenseSearch
