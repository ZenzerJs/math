import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_1_2_0 : CutState := ⟨14,[9217,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[276,4116,8212]),(false,[292,4132,8228]),(false,[324,8260]),(false,[1104]),(false,[1120])],2,10⟩
theorem w2437_empty_6_1_2_1_2_0 : frontier 4 3 w2437_state_6_1_2_1_2_0 = [] := by decide +kernel
theorem w2437_closed_6_1_2_1_2_0 : cutEval 4 w2437_state_6_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_1_2_1_2_0]
  rfl
#print axioms w2437_closed_6_1_2_1_2_0
end ShanDenseSearch
