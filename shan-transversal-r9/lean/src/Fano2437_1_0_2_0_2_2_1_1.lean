import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_2_0_2_2_1_1_0
import Fano2437_1_0_2_0_2_2_1_1_1
import Fano2437_1_0_2_0_2_2_1_1_2
import Fano2437_1_0_2_0_2_2_1_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_0_2_2_1_1 : CutState := ⟨12,[10272,6152,9220,8712,2562,1552,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034]),(false,[274,8210]),(false,[162,1058]),(false,[322,8258]),(false,[140,268]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[608])],0,10⟩
theorem w2437_kids_1_0_2_0_2_2_1_1 : frontier 4 1 w2437_state_1_0_2_0_2_2_1_1 = [w2437_state_1_0_2_0_2_2_1_1_0,w2437_state_1_0_2_0_2_2_1_1_1,w2437_state_1_0_2_0_2_2_1_1_2,w2437_state_1_0_2_0_2_2_1_1_3] := by decide +kernel
theorem w2437_closed_1_0_2_0_2_2_1_1 : cutEval 4 w2437_state_1_0_2_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_2_0_2_2_1_1]
  simp [w2437_closed_1_0_2_0_2_2_1_1_0,w2437_closed_1_0_2_0_2_2_1_1_1,w2437_closed_1_0_2_0_2_2_1_1_2,w2437_closed_1_0_2_0_2_2_1_1_3]
#print axioms w2437_closed_1_0_2_0_2_2_1_1
end ShanDenseSearch
