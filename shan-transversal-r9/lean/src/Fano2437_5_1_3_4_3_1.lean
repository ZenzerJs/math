import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_4_3_1 : CutState := ⟨14,[9218,8712,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[530]),(false,[162]),(false,[194,578,4162]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[592]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_5_1_3_4_3_1 : frontier 4 3 w2437_state_5_1_3_4_3_1 = [] := by decide +kernel
theorem w2437_closed_5_1_3_4_3_1 : cutEval 4 w2437_state_5_1_3_4_3_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_1_3_4_3_1]
  rfl
#print axioms w2437_closed_5_1_3_4_3_1
end ShanDenseSearch
