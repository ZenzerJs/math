import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_0_1_2 : CutState := ⟨14,[9224,8708,2562,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[4132]),(false,[2116,4164]),(false,[208,336,8272]),(false,[224,608,1120,8288])],2,10⟩
theorem w2437_empty_1_0_2_0_1_2 : frontier 4 3 w2437_state_1_0_2_0_1_2 = [] := by decide +kernel
theorem w2437_closed_1_0_2_0_1_2 : cutEval 4 w2437_state_1_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_0_2_0_1_2]
  rfl
#print axioms w2437_closed_1_0_2_0_1_2
end ShanDenseSearch
