import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_1_2 : CutState := ⟨14,[9232,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[1036,2060,4108]),(false,[148,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[208,336,2128]),(false,[352,1120,8288])],2,10⟩
theorem w2437_empty_2_0_2_1_1_2 : frontier 4 2 w2437_state_2_0_2_1_1_2 = [] := by decide +kernel
theorem w2437_closed_2_0_2_1_1_2 : cutEval 4 w2437_state_2_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_2_1_1_2]
  rfl
#print axioms w2437_closed_2_0_2_1_1_2
end ShanDenseSearch
