import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_3_2_1 : CutState := ⟨13,[6152,9220,8712,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[546]),(false,[322,8258]),(false,[140,268]),(false,[148,276]),(false,[548,2084]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],1,10⟩
theorem w2437_empty_5_0_4_3_3_2_1 : frontier 4 4 w2437_state_5_0_4_3_3_2_1 = [] := by decide +kernel
theorem w2437_closed_5_0_4_3_3_2_1 : cutEval 4 w2437_state_5_0_4_3_3_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_4_3_3_2_1]
  rfl
#print axioms w2437_closed_5_0_4_3_3_2_1
end ShanDenseSearch
