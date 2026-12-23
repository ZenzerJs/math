import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_2_0_0_2_2_0 : CutState := ⟨11,[145,10248,6176,9217,4609,1552,8464,2305,7,56,73,896,3200,12416,5376],[(false,[]),(false,[138,266,522,1034,4106]),(false,[2066,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[2068,4116]),(false,[164,1060,8228]),(false,[196]),(false,[2128]),(false,[8288])],0,9⟩
theorem w2437_empty_7_0_3_2_0_0_2_2_0 : frontier 4 5 w2437_state_7_0_3_2_0_0_2_2_0 = [] := by decide +kernel
theorem w2437_closed_7_0_3_2_0_0_2_2_0 : cutEval 4 w2437_state_7_0_3_2_0_0_2_2_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_3_2_0_0_2_2_0]
  rfl
#print axioms w2437_closed_7_0_3_2_0_0_2_2_0
end ShanDenseSearch
