import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_2_2_0_1_0_0
import Fano2437_2_1_2_2_0_1_0_1
import Fano2437_2_1_2_2_0_1_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_2_0_1_0 : CutState := ⟨13,[6152,9220,8705,4612,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_kids_2_1_2_2_0_1_0 : frontier 4 1 w2437_state_2_1_2_2_0_1_0 = [w2437_state_2_1_2_2_0_1_0_0,w2437_state_2_1_2_2_0_1_0_1,w2437_state_2_1_2_2_0_1_0_2] := by decide +kernel
theorem w2437_closed_2_1_2_2_0_1_0 : cutEval 4 w2437_state_2_1_2_2_0_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_2_2_0_1_0]
  simp [w2437_closed_2_1_2_2_0_1_0_0,w2437_closed_2_1_2_2_0_1_0_1,w2437_closed_2_1_2_2_0_1_0_2]
#print axioms w2437_closed_2_1_2_2_0_1_0
end ShanDenseSearch
