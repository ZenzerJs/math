import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_2_2_3 : CutState := ⟨14,[9248,8708,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[2144])],2,10⟩
theorem w2437_empty_5_1_2_2_2_3 : frontier 4 6 w2437_state_5_1_2_2_2_3 = [] := by decide +kernel
theorem w2437_closed_5_1_2_2_2_3 : cutEval 4 w2437_state_5_1_2_2_2_3 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_1_2_2_2_3]
  rfl
#print axioms w2437_closed_5_1_2_2_2_3
end ShanDenseSearch
