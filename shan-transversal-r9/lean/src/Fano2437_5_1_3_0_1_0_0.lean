import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_0_1_0_0 : CutState := ⟨13,[6152,9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[208,592,2128,4176]),(false,[352,2144])],1,10⟩
theorem w2437_empty_5_1_3_0_1_0_0 : frontier 4 3 w2437_state_5_1_3_0_1_0_0 = [] := by decide +kernel
theorem w2437_closed_5_1_3_0_1_0_0 : cutEval 4 w2437_state_5_1_3_0_1_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_1_3_0_1_0_0]
  rfl
#print axioms w2437_closed_5_1_3_0_1_0_0
end ShanDenseSearch
