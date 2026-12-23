import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_1_2_1_0_2_0_1_0
import Fano2437_4_1_2_1_0_2_0_1_1
import Fano2437_4_1_2_1_0_2_0_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_1_0_2_0_1 : CutState := ⟨12,[6160,9217,8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,4132]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem w2437_kids_4_1_2_1_0_2_0_1 : frontier 4 1 w2437_state_4_1_2_1_0_2_0_1 = [w2437_state_4_1_2_1_0_2_0_1_0,w2437_state_4_1_2_1_0_2_0_1_1,w2437_state_4_1_2_1_0_2_0_1_2] := by decide +kernel
theorem w2437_closed_4_1_2_1_0_2_0_1 : cutEval 4 w2437_state_4_1_2_1_0_2_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_1_2_1_0_2_0_1]
  simp [w2437_closed_4_1_2_1_0_2_0_1_0,w2437_closed_4_1_2_1_0_2_0_1_1,w2437_closed_4_1_2_1_0_2_0_1_2]
#print axioms w2437_closed_4_1_2_1_0_2_0_1
end ShanDenseSearch
