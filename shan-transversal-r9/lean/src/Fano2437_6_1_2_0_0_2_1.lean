import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_2_0_0_2_1_0
import Fano2437_6_1_2_0_0_2_1_1
import Fano2437_6_1_2_0_0_2_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_0_0_2_1 : CutState := ⟨13,[6152,9220,4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_kids_6_1_2_0_0_2_1 : frontier 4 1 w2437_state_6_1_2_0_0_2_1 = [w2437_state_6_1_2_0_0_2_1_0,w2437_state_6_1_2_0_0_2_1_1,w2437_state_6_1_2_0_0_2_1_2] := by decide +kernel
theorem w2437_closed_6_1_2_0_0_2_1 : cutEval 4 w2437_state_6_1_2_0_0_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_2_0_0_2_1]
  simp [w2437_closed_6_1_2_0_0_2_1_0,w2437_closed_6_1_2_0_0_2_1_1,w2437_closed_6_1_2_0_0_2_1_2]
#print axioms w2437_closed_6_1_2_0_0_2_1
end ShanDenseSearch
