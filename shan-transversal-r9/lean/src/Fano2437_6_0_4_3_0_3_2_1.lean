import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_4_3_0_3_2_1_0
import Fano2437_6_0_4_3_0_3_2_1_1
import Fano2437_6_0_4_3_0_3_2_1_2
import Fano2437_6_0_4_3_0_3_2_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_3_2_1 : CutState := ⟨12,[10244,6152,9224,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[274,8210]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[148,276,1044]),(false,[548,4132]),(false,[196,4164]),(false,[336]),(false,[])],0,10⟩
theorem w2437_kids_6_0_4_3_0_3_2_1 : frontier 4 1 w2437_state_6_0_4_3_0_3_2_1 = [w2437_state_6_0_4_3_0_3_2_1_0,w2437_state_6_0_4_3_0_3_2_1_1,w2437_state_6_0_4_3_0_3_2_1_2,w2437_state_6_0_4_3_0_3_2_1_3] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_3_2_1 : cutEval 4 w2437_state_6_0_4_3_0_3_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_4_3_0_3_2_1]
  simp [w2437_closed_6_0_4_3_0_3_2_1_0,w2437_closed_6_0_4_3_0_3_2_1_1,w2437_closed_6_0_4_3_0_3_2_1_2,w2437_closed_6_0_4_3_0_3_2_1_3]
#print axioms w2437_closed_6_0_4_3_0_3_2_1
end ShanDenseSearch
