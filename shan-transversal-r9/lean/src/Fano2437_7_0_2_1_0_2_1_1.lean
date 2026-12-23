import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_2_1_1 : CutState := ⟨12,[10256,6152,9220,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138]),(false,[146,274,530,1042]),(false,[290,8226]),(false,[]),(false,[140]),(false,[148,276,532,4116]),(false,[292,2084]),(false,[196,2116,4164]),(false,[208]),(false,[])],0,10⟩
theorem w2437_empty_7_0_2_1_0_2_1_1 : frontier 4 1 w2437_state_7_0_2_1_0_2_1_1 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_2_1_1 : cutEval 4 w2437_state_7_0_2_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_0_2_1_0_2_1_1]
  rfl
#print axioms w2437_closed_7_0_2_1_0_2_1_1
end ShanDenseSearch
