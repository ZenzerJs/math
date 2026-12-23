import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_4_0_3_2_1_0 : CutState := ⟨11,[145,10244,6152,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,268,524]),(false,[532,4116]),(false,[164,292,1060]),(false,[196]),(false,[]),(false,[352])],0,9⟩
theorem w2437_empty_6_0_3_4_0_3_2_1_0 : frontier 4 4 w2437_state_6_0_3_4_0_3_2_1_0 = [] := by decide +kernel
theorem w2437_closed_6_0_3_4_0_3_2_1_0 : cutEval 4 w2437_state_6_0_3_4_0_3_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_3_4_0_3_2_1_0]
  rfl
#print axioms w2437_closed_6_0_3_4_0_3_2_1_0
end ShanDenseSearch
