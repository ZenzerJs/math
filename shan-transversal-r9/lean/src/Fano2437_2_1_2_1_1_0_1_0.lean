import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_2_1_1_0_1_0_0
import Fano2437_2_1_2_1_1_0_1_0_1
import Fano2437_2_1_2_1_1_0_1_0_2
import Fano2437_2_1_2_1_1_0_1_0_3
import Fano2437_2_1_2_1_1_0_1_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_0_1_0 : CutState := ⟨12,[10256,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,4116]),(false,[2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_kids_2_1_2_1_1_0_1_0 : frontier 4 1 w2437_state_2_1_2_1_1_0_1_0 = [w2437_state_2_1_2_1_1_0_1_0_0,w2437_state_2_1_2_1_1_0_1_0_1,w2437_state_2_1_2_1_1_0_1_0_2,w2437_state_2_1_2_1_1_0_1_0_3,w2437_state_2_1_2_1_1_0_1_0_4] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_0_1_0 : cutEval 4 w2437_state_2_1_2_1_1_0_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_2_1_1_0_1_0]
  simp [w2437_closed_2_1_2_1_1_0_1_0_0,w2437_closed_2_1_2_1_1_0_1_0_1,w2437_closed_2_1_2_1_1_0_1_0_2,w2437_closed_2_1_2_1_1_0_1_0_3,w2437_closed_2_1_2_1_1_0_1_0_4]
#print axioms w2437_closed_2_1_2_1_1_0_1_0
end ShanDenseSearch
