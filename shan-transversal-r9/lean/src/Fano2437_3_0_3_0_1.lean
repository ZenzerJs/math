import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_0_3_0_1_0
import Fano2437_3_0_3_0_1_1
import Fano2437_3_0_3_0_1_2
import Fano2437_3_0_3_0_1_3
import Fano2437_3_0_3_0_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_0_1 : CutState := ⟨15,[4624,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,1104,2128]),(false,[224,1120])],3,10⟩
theorem w2437_kids_3_0_3_0_1 : frontier 4 1 w2437_state_3_0_3_0_1 = [w2437_state_3_0_3_0_1_0,w2437_state_3_0_3_0_1_1,w2437_state_3_0_3_0_1_2,w2437_state_3_0_3_0_1_3,w2437_state_3_0_3_0_1_4] := by decide +kernel
theorem w2437_closed_3_0_3_0_1 : cutEval 4 w2437_state_3_0_3_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_0_3_0_1]
  simp [w2437_closed_3_0_3_0_1_0,w2437_closed_3_0_3_0_1_1,w2437_closed_3_0_3_0_1_2,w2437_closed_3_0_3_0_1_3,w2437_closed_3_0_3_0_1_4]
#print axioms w2437_closed_3_0_3_0_1
end ShanDenseSearch
