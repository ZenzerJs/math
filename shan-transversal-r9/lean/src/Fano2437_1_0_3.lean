import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_3_0
import Fano2437_1_0_3_1
import Fano2437_1_0_3_2
import Fano2437_1_0_3_3
import Fano2437_1_0_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3 : CutState := ⟨17,[1568,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],5,10⟩
theorem w2437_kids_1_0_3 : frontier 4 1 w2437_state_1_0_3 = [w2437_state_1_0_3_0,w2437_state_1_0_3_1,w2437_state_1_0_3_2,w2437_state_1_0_3_3,w2437_state_1_0_3_4] := by decide +kernel
theorem w2437_closed_1_0_3 : cutEval 4 w2437_state_1_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_3]
  simp [w2437_closed_1_0_3_0,w2437_closed_1_0_3_1,w2437_closed_1_0_3_2,w2437_closed_1_0_3_3,w2437_closed_1_0_3_4]
#print axioms w2437_closed_1_0_3
end ShanDenseSearch
