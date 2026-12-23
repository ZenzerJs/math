import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_1_0_1_1_1 : CutState := ⟨13,[6160,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[]),(false,[548]),(false,[2116,4164]),(false,[208,1104]),(false,[608])],1,10⟩
theorem w2437_empty_0_0_1_0_1_1_1 : frontier 4 2 w2437_state_0_0_1_0_1_1_1 = [] := by decide +kernel
theorem w2437_closed_0_0_1_0_1_1_1 : cutEval 4 w2437_state_0_0_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_0_1_0_1_1_1]
  rfl
#print axioms w2437_closed_0_0_1_0_1_1_1
end ShanDenseSearch
