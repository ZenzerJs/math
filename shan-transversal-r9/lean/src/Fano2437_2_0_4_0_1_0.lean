import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_0_1_0 : CutState := ⟨14,[9217,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_empty_2_0_4_0_1_0 : frontier 4 6 w2437_state_2_0_4_0_1_0 = [] := by decide +kernel
theorem w2437_closed_2_0_4_0_1_0 : cutEval 4 w2437_state_2_0_4_0_1_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_2_0_4_0_1_0]
  rfl
#print axioms w2437_closed_2_0_4_0_1_0
end ShanDenseSearch
