import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_3_2_0_1 : CutState := ⟨13,[9220,8705,4612,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,1042]),(false,[546]),(false,[578,1090]),(false,[140,2060]),(false,[148,276]),(false,[2084]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,10⟩
theorem w2437_empty_4_1_2_3_2_0_1 : frontier 4 5 w2437_state_4_1_2_3_2_0_1 = [] := by decide +kernel
theorem w2437_closed_4_1_2_3_2_0_1 : cutEval 4 w2437_state_4_1_2_3_2_0_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_4_1_2_3_2_0_1]
  rfl
#print axioms w2437_closed_4_1_2_3_2_0_1
end ShanDenseSearch
