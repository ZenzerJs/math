import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_1_1_1_3_0_2_0_0
import Fano2437_1_1_1_1_3_0_2_0_1
import Fano2437_1_1_1_1_3_0_2_0_2
import Fano2437_1_1_1_1_3_0_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_3_0_2_0 : CutState := ⟨12,[10248,6160,9217,8736,2564,1544,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,2081,4129]),(false,[138,4106]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,4108]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[8272]),(false,[])],0,10⟩
theorem w2437_kids_1_1_1_1_3_0_2_0 : frontier 4 1 w2437_state_1_1_1_1_3_0_2_0 = [w2437_state_1_1_1_1_3_0_2_0_0,w2437_state_1_1_1_1_3_0_2_0_1,w2437_state_1_1_1_1_3_0_2_0_2,w2437_state_1_1_1_1_3_0_2_0_3] := by decide +kernel
theorem w2437_closed_1_1_1_1_3_0_2_0 : cutEval 4 w2437_state_1_1_1_1_3_0_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_1_1_1_3_0_2_0]
  simp [w2437_closed_1_1_1_1_3_0_2_0_0,w2437_closed_1_1_1_1_3_0_2_0_1,w2437_closed_1_1_1_1_3_0_2_0_2,w2437_closed_1_1_1_1_3_0_2_0_3]
#print axioms w2437_closed_1_1_1_1_3_0_2_0
end ShanDenseSearch
