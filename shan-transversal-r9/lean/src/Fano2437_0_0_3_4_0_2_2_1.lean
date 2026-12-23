import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_3_4_0_2_2_1 : CutState := ⟨12,[10244,6152,8712,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,268,1036]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[592]),(false,[])],0,10⟩
theorem w2437_empty_0_0_3_4_0_2_2_1 : frontier 4 5 w2437_state_0_0_3_4_0_2_2_1 = [] := by decide +kernel
theorem w2437_closed_0_0_3_4_0_2_2_1 : cutEval 4 w2437_state_0_0_3_4_0_2_2_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_0_0_3_4_0_2_2_1]
  rfl
#print axioms w2437_closed_0_0_3_4_0_2_2_1
end ShanDenseSearch
