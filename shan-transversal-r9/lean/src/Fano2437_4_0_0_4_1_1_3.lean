import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_0_4_1_1_3 : CutState := ⟨13,[9248,8708,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060]),(false,[]),(false,[164,292]),(false,[324,2116]),(false,[592]),(false,[224,4192])],1,10⟩
theorem w2437_empty_4_0_0_4_1_1_3 : frontier 4 1 w2437_state_4_0_0_4_1_1_3 = [] := by decide +kernel
theorem w2437_closed_4_0_0_4_1_1_3 : cutEval 4 w2437_state_4_0_0_4_1_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_0_4_1_1_3]
  rfl
#print axioms w2437_closed_4_0_0_4_1_1_3
end ShanDenseSearch
