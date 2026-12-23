import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_4_3_0_0_0 : CutState := ⟨13,[9217,8706,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,10⟩
theorem w2437_empty_3_0_4_3_0_0_0 : frontier 4 6 w2437_state_3_0_4_3_0_0_0 = [] := by decide +kernel
theorem w2437_closed_3_0_4_3_0_0_0 : cutEval 4 w2437_state_3_0_4_3_0_0_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_3_0_4_3_0_0_0]
  rfl
#print axioms w2437_closed_3_0_4_3_0_0_0
end ShanDenseSearch
