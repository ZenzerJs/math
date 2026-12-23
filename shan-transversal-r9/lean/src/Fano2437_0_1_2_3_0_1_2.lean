import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_3_0_1_2 : CutState := ⟨13,[6176,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241]),(false,[145,273,1041,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[2116,4164]),(false,[336]),(false,[])],1,10⟩
theorem w2437_empty_0_1_2_3_0_1_2 : frontier 4 1 w2437_state_0_1_2_3_0_1_2 = [] := by decide +kernel
theorem w2437_closed_0_1_2_3_0_1_2 : cutEval 4 w2437_state_0_1_2_3_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_0_1_2_3_0_1_2]
  rfl
#print axioms w2437_closed_0_1_2_3_0_1_2
end ShanDenseSearch
