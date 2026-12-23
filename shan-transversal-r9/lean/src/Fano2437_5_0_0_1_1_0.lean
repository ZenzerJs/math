import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_0_1_1_0_0
import Fano2437_5_0_0_1_1_0_1
import Fano2437_5_0_0_1_1_0_2
import Fano2437_5_0_0_1_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_1_1_0 : CutState := ⟨14,[9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,10⟩
theorem w2437_kids_5_0_0_1_1_0 : frontier 4 1 w2437_state_5_0_0_1_1_0 = [w2437_state_5_0_0_1_1_0_0,w2437_state_5_0_0_1_1_0_1,w2437_state_5_0_0_1_1_0_2,w2437_state_5_0_0_1_1_0_3] := by decide +kernel
theorem w2437_closed_5_0_0_1_1_0 : cutEval 4 w2437_state_5_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_0_1_1_0]
  simp [w2437_closed_5_0_0_1_1_0_0,w2437_closed_5_0_0_1_1_0_1,w2437_closed_5_0_0_1_1_0_2,w2437_closed_5_0_0_1_1_0_3]
#print axioms w2437_closed_5_0_0_1_1_0
end ShanDenseSearch
