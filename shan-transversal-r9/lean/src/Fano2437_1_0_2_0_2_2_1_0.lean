import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_0_2_2_1_0 : CutState := ⟨12,[10256,6152,9220,8712,2562,1552,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274]),(false,[8226]),(false,[322,8258]),(false,[140,268]),(false,[4116]),(false,[]),(false,[2116,4164]),(false,[]),(false,[])],0,10⟩
theorem w2437_empty_1_0_2_0_2_2_1_0 : frontier 4 1 w2437_state_1_0_2_0_2_2_1_0 = [] := by decide +kernel
theorem w2437_closed_1_0_2_0_2_2_1_0 : cutEval 4 w2437_state_1_0_2_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_2_0_2_2_1_0]
  rfl
#print axioms w2437_closed_1_0_2_0_2_2_1_0
end ShanDenseSearch
