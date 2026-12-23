import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_0_3_4_0_0_2_0_0
import Fano2437_3_0_3_4_0_0_2_0_1
import Fano2437_3_0_3_4_0_0_2_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_4_0_0_2_0 : CutState := ⟨12,[10244,9224,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,268,524,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],0,10⟩
theorem w2437_kids_3_0_3_4_0_0_2_0 : frontier 4 1 w2437_state_3_0_3_4_0_0_2_0 = [w2437_state_3_0_3_4_0_0_2_0_0,w2437_state_3_0_3_4_0_0_2_0_1,w2437_state_3_0_3_4_0_0_2_0_2] := by decide +kernel
theorem w2437_closed_3_0_3_4_0_0_2_0 : cutEval 4 w2437_state_3_0_3_4_0_0_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_0_3_4_0_0_2_0]
  simp [w2437_closed_3_0_3_4_0_0_2_0_0,w2437_closed_3_0_3_4_0_0_2_0_1,w2437_closed_3_0_3_4_0_0_2_0_2]
#print axioms w2437_closed_3_0_3_4_0_0_2_0
end ShanDenseSearch
