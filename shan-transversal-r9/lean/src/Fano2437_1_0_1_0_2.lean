import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_1_0_2_0
import Fano2437_1_0_1_0_2_1
import Fano2437_1_0_1_0_2_2
import Fano2437_1_0_1_0_2_3
import Fano2437_1_0_1_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_0_2 : CutState := ⟨15,[8720,2562,1544,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106,8202]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_kids_1_0_1_0_2 : frontier 4 1 w2437_state_1_0_1_0_2 = [w2437_state_1_0_1_0_2_0,w2437_state_1_0_1_0_2_1,w2437_state_1_0_1_0_2_2,w2437_state_1_0_1_0_2_3,w2437_state_1_0_1_0_2_4] := by decide +kernel
theorem w2437_closed_1_0_1_0_2 : cutEval 4 w2437_state_1_0_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_1_0_2]
  simp [w2437_closed_1_0_1_0_2_0,w2437_closed_1_0_1_0_2_1,w2437_closed_1_0_1_0_2_2,w2437_closed_1_0_1_0_2_3,w2437_closed_1_0_1_0_2_4]
#print axioms w2437_closed_1_0_1_0_2
end ShanDenseSearch
