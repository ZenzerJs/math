import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_2_1_1_2_1_0 : CutState := ⟨12,[10241,6152,9220,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[8258]),(false,[140]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116]),(false,[208]),(false,[224])],0,10⟩
theorem w2437_empty_7_1_2_1_1_2_1_0 : frontier 4 3 w2437_state_7_1_2_1_1_2_1_0 = [] := by decide +kernel
theorem w2437_closed_7_1_2_1_1_2_1_0 : cutEval 4 w2437_state_7_1_2_1_1_2_1_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_1_2_1_1_2_1_0]
  rfl
#print axioms w2437_closed_7_1_2_1_1_2_1_0
end ShanDenseSearch
