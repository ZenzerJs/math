import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_4_0_0
import Fano2437_5_0_4_0_1
import Fano2437_5_0_4_0_2
import Fano2437_5_0_4_0_3
import Fano2437_5_0_4_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_0 : CutState := ⟨16,[2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,10⟩
theorem w2437_kids_5_0_4_0 : frontier 4 1 w2437_state_5_0_4_0 = [w2437_state_5_0_4_0_0,w2437_state_5_0_4_0_1,w2437_state_5_0_4_0_2,w2437_state_5_0_4_0_3,w2437_state_5_0_4_0_4] := by decide +kernel
theorem w2437_closed_5_0_4_0 : cutEval 4 w2437_state_5_0_4_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_4_0]
  simp [w2437_closed_5_0_4_0_0,w2437_closed_5_0_4_0_1,w2437_closed_5_0_4_0_2,w2437_closed_5_0_4_0_3,w2437_closed_5_0_4_0_4]
#print axioms w2437_closed_5_0_4_0
end ShanDenseSearch
