import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_3_2_2 : CutState := ⟨14,[9232,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[522,1034,2058,4106]),(false,[146,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276]),(false,[]),(false,[196,324,2116,8260]),(false,[208,336]),(false,[])],2,10⟩
theorem w2437_empty_6_0_2_3_2_2 : frontier 4 1 w2437_state_6_0_2_3_2_2 = [] := by decide +kernel
theorem w2437_closed_6_0_2_3_2_2 : cutEval 4 w2437_state_6_0_2_3_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_6_0_2_3_2_2]
  rfl
#print axioms w2437_closed_6_0_2_3_2_2
end ShanDenseSearch
