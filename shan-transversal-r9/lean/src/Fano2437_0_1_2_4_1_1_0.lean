import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_4_1_1_0 : CutState := ⟨13,[6145,8708,4610,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,529,1041,8209]),(false,[161,289,1057,8225]),(false,[138,1034]),(false,[]),(false,[1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,10⟩
theorem w2437_empty_0_1_2_4_1_1_0 : frontier 4 2 w2437_state_0_1_2_4_1_1_0 = [] := by decide +kernel
theorem w2437_closed_0_1_2_4_1_1_0 : cutEval 4 w2437_state_0_1_2_4_1_1_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_1_2_4_1_1_0]
  rfl
#print axioms w2437_closed_0_1_2_4_1_1_0
end ShanDenseSearch
