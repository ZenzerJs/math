import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_0_2_1 : CutState := ⟨13,[6148,8720,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,1036]),(false,[148,276,1044]),(false,[548,1060,8228]),(false,[196]),(false,[2128]),(false,[])],1,10⟩
theorem w2437_empty_0_0_2_2_0_2_1 : frontier 4 2 w2437_state_0_0_2_2_0_2_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_0_2_1 : cutEval 4 w2437_state_0_0_2_2_0_2_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_0_2_2_0_2_1]
  rfl
#print axioms w2437_closed_0_0_2_2_0_2_1
end ShanDenseSearch
