import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_4_0_1_1_1 : CutState := ⟨12,[10256,6152,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057,8225]),(false,[138,522,1034]),(false,[530]),(false,[8226]),(false,[578,1090]),(false,[140,1036]),(false,[4116]),(false,[292]),(false,[2116,4164]),(false,[]),(false,[352])],0,10⟩
theorem w2437_empty_0_1_2_4_0_1_1_1 : frontier 4 4 w2437_state_0_1_2_4_0_1_1_1 = [] := by decide +kernel
theorem w2437_closed_0_1_2_4_0_1_1_1 : cutEval 4 w2437_state_0_1_2_4_0_1_1_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_1_2_4_0_1_1_1]
  rfl
#print axioms w2437_closed_0_1_2_4_0_1_1_1
end ShanDenseSearch
