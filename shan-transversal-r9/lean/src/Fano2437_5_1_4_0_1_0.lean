import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_4_0_1_0_0
import Fano2437_5_1_4_0_1_0_1
import Fano2437_5_1_4_0_1_0_2
import Fano2437_5_1_4_0_1_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_4_0_1_0 : CutState := ⟨14,[9217,8708,2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10248,10256]),(false,[145,273,4113]),(false,[161,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_kids_5_1_4_0_1_0 : frontier 4 1 w2437_state_5_1_4_0_1_0 = [w2437_state_5_1_4_0_1_0_0,w2437_state_5_1_4_0_1_0_1,w2437_state_5_1_4_0_1_0_2,w2437_state_5_1_4_0_1_0_3] := by decide +kernel
theorem w2437_closed_5_1_4_0_1_0 : cutEval 4 w2437_state_5_1_4_0_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_4_0_1_0]
  simp [w2437_closed_5_1_4_0_1_0_0,w2437_closed_5_1_4_0_1_0_1,w2437_closed_5_1_4_0_1_0_2,w2437_closed_5_1_4_0_1_0_3]
#print axioms w2437_closed_5_1_4_0_1_0
end ShanDenseSearch
