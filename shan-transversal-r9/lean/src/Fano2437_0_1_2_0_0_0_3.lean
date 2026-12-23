import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_0_0_0_3 : CutState := ⟨13,[6176,8708,4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,1034]),(false,[]),(false,[8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,10⟩
theorem w2437_empty_0_1_2_0_0_0_3 : frontier 4 2 w2437_state_0_1_2_0_0_0_3 = [] := by decide +kernel
theorem w2437_closed_0_1_2_0_0_0_3 : cutEval 4 w2437_state_0_1_2_0_0_0_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_1_2_0_0_0_3]
  rfl
#print axioms w2437_closed_0_1_2_0_0_0_3
end ShanDenseSearch
