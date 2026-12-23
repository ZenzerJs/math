import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_4_0_1_0 : CutState := ⟨13,[9217,8708,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,10⟩
theorem w2437_empty_3_0_3_4_0_1_0 : frontier 4 5 w2437_state_3_0_3_4_0_1_0 = [] := by decide +kernel
theorem w2437_closed_3_0_3_4_0_1_0 : cutEval 4 w2437_state_3_0_3_4_0_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_0_3_4_0_1_0]
  rfl
#print axioms w2437_closed_3_0_3_4_0_1_0
end ShanDenseSearch
