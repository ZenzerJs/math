import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_0_0_2_1_0_2 : CutState := ⟨11,[10256,6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042]),(false,[290,8226]),(false,[]),(false,[140,524]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_empty_6_0_2_0_0_2_1_0_2 : frontier 4 3 w2437_state_6_0_2_0_0_2_1_0_2 = [] := by decide +kernel
theorem w2437_closed_6_0_2_0_0_2_1_0_2 : cutEval 4 w2437_state_6_0_2_0_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_0_2_0_0_2_1_0_2]
  rfl
#print axioms w2437_closed_6_0_2_0_0_2_1_0_2
end ShanDenseSearch
