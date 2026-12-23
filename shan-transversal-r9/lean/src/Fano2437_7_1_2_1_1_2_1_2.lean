import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_2_1_2 : CutState := ⟨12,[10272,6152,9220,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[]),(false,[224])],0,10⟩
theorem w2437_empty_7_1_2_1_1_2_1_2 : frontier 4 3 w2437_state_7_1_2_1_1_2_1_2 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_2_1_2 : cutEval 4 w2437_state_7_1_2_1_1_2_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_1_2_1_1_2_1_2]
  rfl
#print axioms w2437_closed_7_1_2_1_1_2_1_2
end ShanDenseSearch
