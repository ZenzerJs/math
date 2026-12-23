import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_1_3 : CutState := ⟨14,[9248,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,2058]),(false,[146,274,1042,8210]),(false,[162,290,2082]),(false,[194,322,2114,8258]),(false,[2060,4108]),(false,[532,1044]),(false,[164,548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224])],2,10⟩
theorem w2437_empty_7_0_2_1_1_3 : frontier 4 3 w2437_state_7_0_2_1_1_3 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_1_3 : cutEval 4 w2437_state_7_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_1_1_3]
  rfl
#print axioms w2437_closed_7_0_2_1_1_3
end ShanDenseSearch
