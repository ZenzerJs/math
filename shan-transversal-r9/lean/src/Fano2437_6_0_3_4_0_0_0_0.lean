import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_4_0_0_0_0 : CutState := ⟨12,[10242,6152,9217,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034]),(false,[530,4114]),(false,[162,290,1058]),(false,[194]),(false,[140,268,524,1036,8204]),(false,[2068]),(false,[292,8228]),(false,[]),(false,[592,2128,4176]),(false,[352])],0,10⟩
theorem w2437_empty_6_0_3_4_0_0_0_0 : frontier 4 5 w2437_state_6_0_3_4_0_0_0_0 = [] := by decide +kernel
theorem w2437_closed_6_0_3_4_0_0_0_0 : cutEval 4 w2437_state_6_0_3_4_0_0_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_6_0_3_4_0_0_0_0]
  rfl
#print axioms w2437_closed_6_0_3_4_0_0_0_0
end ShanDenseSearch
