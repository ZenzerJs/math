import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_2_1_3 : CutState := ⟨14,[8736,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],2,10⟩
theorem w2437_empty_0_1_2_2_1_3 : frontier 4 6 w2437_state_0_1_2_2_1_3 = [] := by decide +kernel
theorem w2437_closed_0_1_2_2_1_3 : cutEval 4 w2437_state_0_1_2_2_1_3 = false := by
  rw [← frontier_correct 4 6,w2437_empty_0_1_2_2_1_3]
  rfl
#print axioms w2437_closed_0_1_2_2_1_3
end ShanDenseSearch
