import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_2_2_0_0
import Fano2437_2_0_2_2_2_0_1
import Fano2437_2_0_2_2_2_0_2
import Fano2437_2_0_2_2_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_2_0 : CutState := ⟨14,[9217,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_kids_2_0_2_2_2_0 : frontier 4 1 w2437_state_2_0_2_2_2_0 = [w2437_state_2_0_2_2_2_0_0,w2437_state_2_0_2_2_2_0_1,w2437_state_2_0_2_2_2_0_2,w2437_state_2_0_2_2_2_0_3] := by decide +kernel
theorem w2437_closed_2_0_2_2_2_0 : cutEval 4 w2437_state_2_0_2_2_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_2_2_0]
  simp [w2437_closed_2_0_2_2_2_0_0,w2437_closed_2_0_2_2_2_0_1,w2437_closed_2_0_2_2_2_0_2,w2437_closed_2_0_2_2_2_0_3]
#print axioms w2437_closed_2_0_2_2_2_0
end ShanDenseSearch
