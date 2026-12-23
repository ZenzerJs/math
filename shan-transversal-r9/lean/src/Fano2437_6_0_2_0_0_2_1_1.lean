import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_0_0_2_1_1_0
import Fano2437_6_0_2_0_0_2_1_1_1
import Fano2437_6_0_2_0_0_2_1_1_2
import Fano2437_6_0_2_0_0_2_1_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_0_0_2_1_1 : CutState := ⟨12,[10272,6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034]),(false,[274,8210]),(false,[162,290,1058]),(false,[]),(false,[140,524]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem w2437_kids_6_0_2_0_0_2_1_1 : frontier 4 1 w2437_state_6_0_2_0_0_2_1_1 = [w2437_state_6_0_2_0_0_2_1_1_0,w2437_state_6_0_2_0_0_2_1_1_1,w2437_state_6_0_2_0_0_2_1_1_2,w2437_state_6_0_2_0_0_2_1_1_3] := by decide +kernel
theorem w2437_closed_6_0_2_0_0_2_1_1 : cutEval 4 w2437_state_6_0_2_0_0_2_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_0_0_2_1_1]
  simp [w2437_closed_6_0_2_0_0_2_1_1_0,w2437_closed_6_0_2_0_0_2_1_1_1,w2437_closed_6_0_2_0_0_2_1_1_2,w2437_closed_6_0_2_0_0_2_1_1_3]
#print axioms w2437_closed_6_0_2_0_0_2_1_1
end ShanDenseSearch
