import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_2_0
import Fano2437_1_0_2_1
import Fano2437_1_0_2_2
import Fano2437_1_0_2_3
import Fano2437_1_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2 : CutState := ⟨17,[1552,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2592]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],5,10⟩
theorem w2437_kids_1_0_2 : frontier 4 1 w2437_state_1_0_2 = [w2437_state_1_0_2_0,w2437_state_1_0_2_1,w2437_state_1_0_2_2,w2437_state_1_0_2_3,w2437_state_1_0_2_4] := by decide +kernel
theorem w2437_closed_1_0_2 : cutEval 4 w2437_state_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_2]
  simp [w2437_closed_1_0_2_0,w2437_closed_1_0_2_1,w2437_closed_1_0_2_2,w2437_closed_1_0_2_3,w2437_closed_1_0_2_4]
#print axioms w2437_closed_1_0_2
end ShanDenseSearch
