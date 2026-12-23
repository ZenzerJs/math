import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_2_1_0 : CutState := ⟨12,[10242,6152,9220,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138]),(false,[146,274,530,1042]),(false,[162,290,546,1058]),(false,[]),(false,[140]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[208]),(false,[224])],0,10⟩
theorem w2437_empty_7_0_2_1_0_2_1_0 : frontier 4 5 w2437_state_7_0_2_1_0_2_1_0 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_2_1_0 : cutEval 4 w2437_state_7_0_2_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_2_1_0_2_1_0]
  rfl
#print axioms w2437_closed_7_0_2_1_0_2_1_0
end ShanDenseSearch
