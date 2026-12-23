import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_2_0_1_1_0
import Fano2437_6_1_2_0_1_1_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_0_1_1 : CutState := ⟨14,[9220,4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_kids_6_1_2_0_1_1 : frontier 4 1 w2437_state_6_1_2_0_1_1 = [w2437_state_6_1_2_0_1_1_0,w2437_state_6_1_2_0_1_1_1] := by decide +kernel
theorem w2437_closed_6_1_2_0_1_1 : cutEval 4 w2437_state_6_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_2_0_1_1]
  simp [w2437_closed_6_1_2_0_1_1_0,w2437_closed_6_1_2_0_1_1_1]
#print axioms w2437_closed_6_1_2_0_1_1
end ShanDenseSearch
