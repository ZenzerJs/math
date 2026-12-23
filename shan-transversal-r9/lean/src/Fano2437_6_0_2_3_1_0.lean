import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_3_1_0_0
import Fano2437_6_0_2_3_1_0_1
import Fano2437_6_0_2_3_1_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_3_1_0 : CutState := ⟨14,[9217,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],2,10⟩
theorem w2437_kids_6_0_2_3_1_0 : frontier 4 1 w2437_state_6_0_2_3_1_0 = [w2437_state_6_0_2_3_1_0_0,w2437_state_6_0_2_3_1_0_1,w2437_state_6_0_2_3_1_0_2] := by decide +kernel
theorem w2437_closed_6_0_2_3_1_0 : cutEval 4 w2437_state_6_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_3_1_0]
  simp [w2437_closed_6_0_2_3_1_0_0,w2437_closed_6_0_2_3_1_0_1,w2437_closed_6_0_2_3_1_0_2]
#print axioms w2437_closed_6_0_2_3_1_0
end ShanDenseSearch
