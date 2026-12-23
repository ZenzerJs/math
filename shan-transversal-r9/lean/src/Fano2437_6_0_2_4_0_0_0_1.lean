import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_4_0_0_0_1 : CutState := ⟨12,[10244,6152,9217,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,522,1034]),(false,[2066]),(false,[290,8226]),(false,[]),(false,[140,524,1036]),(false,[532,4116]),(false,[164,292,1060,4132]),(false,[196]),(false,[2128]),(false,[224,352])],0,10⟩
theorem w2437_empty_6_0_2_4_0_0_0_1 : frontier 4 4 w2437_state_6_0_2_4_0_0_0_1 = [] := by decide +kernel
theorem w2437_closed_6_0_2_4_0_0_0_1 : cutEval 4 w2437_state_6_0_2_4_0_0_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_2_4_0_0_0_1]
  rfl
#print axioms w2437_closed_6_0_2_4_0_0_0_1
end ShanDenseSearch
