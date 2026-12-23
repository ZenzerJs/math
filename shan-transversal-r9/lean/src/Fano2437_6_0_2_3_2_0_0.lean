import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_3_2_0_0_0
import Fano2437_6_0_2_3_2_0_0_1
import Fano2437_6_0_2_3_2_0_0_2
import Fano2437_6_0_2_3_2_0_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_3_2_0_0 : CutState := ⟨13,[6152,9217,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,1036]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,8260]),(false,[208,336]),(false,[2144])],1,10⟩
theorem w2437_kids_6_0_2_3_2_0_0 : frontier 4 1 w2437_state_6_0_2_3_2_0_0 = [w2437_state_6_0_2_3_2_0_0_0,w2437_state_6_0_2_3_2_0_0_1,w2437_state_6_0_2_3_2_0_0_2,w2437_state_6_0_2_3_2_0_0_3] := by decide +kernel
theorem w2437_closed_6_0_2_3_2_0_0 : cutEval 4 w2437_state_6_0_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_3_2_0_0]
  simp [w2437_closed_6_0_2_3_2_0_0_0,w2437_closed_6_0_2_3_2_0_0_1,w2437_closed_6_0_2_3_2_0_0_2,w2437_closed_6_0_2_3_2_0_0_3]
#print axioms w2437_closed_6_0_2_3_2_0_0
end ShanDenseSearch
