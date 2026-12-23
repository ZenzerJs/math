import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_3_4_0_0 : CutState := ⟨14,[8706,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_3_1_3_4_0_0 : frontier 4 3 w2437_state_3_1_3_4_0_0 = [] := by decide +kernel
theorem w2437_closed_3_1_3_4_0_0 : cutEval 4 w2437_state_3_1_3_4_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_1_3_4_0_0]
  rfl
#print axioms w2437_closed_3_1_3_4_0_0
end ShanDenseSearch
