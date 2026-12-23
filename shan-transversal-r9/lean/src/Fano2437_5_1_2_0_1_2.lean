import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_0_1_2 : CutState := ⟨14,[9232,8708,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10272]),(false,[145,273,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,1058,8226]),(false,[578]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_5_1_2_0_1_2 : frontier 4 4 w2437_state_5_1_2_0_1_2 = [] := by decide +kernel
theorem w2437_closed_5_1_2_0_1_2 : cutEval 4 w2437_state_5_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_2_0_1_2]
  rfl
#print axioms w2437_closed_5_1_2_0_1_2
end ShanDenseSearch
