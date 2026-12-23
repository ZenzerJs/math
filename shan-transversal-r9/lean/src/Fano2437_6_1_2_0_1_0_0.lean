import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_2_0_1_0_0_0
import Fano2437_6_1_2_0_1_0_0_1
import Fano2437_6_1_2_0_1_0_0_2
import Fano2437_6_1_2_0_1_0_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_0_1_0_0 : CutState := ⟨13,[6152,9218,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_kids_6_1_2_0_1_0_0 : frontier 4 1 w2437_state_6_1_2_0_1_0_0 = [w2437_state_6_1_2_0_1_0_0_0,w2437_state_6_1_2_0_1_0_0_1,w2437_state_6_1_2_0_1_0_0_2,w2437_state_6_1_2_0_1_0_0_3] := by decide +kernel
theorem w2437_closed_6_1_2_0_1_0_0 : cutEval 4 w2437_state_6_1_2_0_1_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_2_0_1_0_0]
  simp [w2437_closed_6_1_2_0_1_0_0_0,w2437_closed_6_1_2_0_1_0_0_1,w2437_closed_6_1_2_0_1_0_0_2,w2437_closed_6_1_2_0_1_0_0_3]
#print axioms w2437_closed_6_1_2_0_1_0_0
end ShanDenseSearch
