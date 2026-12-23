import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_0
import Fano2437_2_0_1
import Fano2437_2_0_2
import Fano2437_2_0_3
import Fano2437_2_0_4
import Fano2437_2_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0 : CutState := ⟨18,[2305,7,56,73,896,3200,12416,5376],[(true,[8450,8452,8456,8464,8480]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
theorem w2437_kids_2_0 : frontier 4 1 w2437_state_2_0 = [w2437_state_2_0_0,w2437_state_2_0_1,w2437_state_2_0_2,w2437_state_2_0_3,w2437_state_2_0_4,w2437_state_2_0_5] := by decide +kernel
theorem w2437_closed_2_0 : cutEval 4 w2437_state_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0]
  simp [w2437_closed_2_0_0,w2437_closed_2_0_1,w2437_closed_2_0_2,w2437_closed_2_0_3,w2437_closed_2_0_4,w2437_closed_2_0_5]
#print axioms w2437_closed_2_0
end ShanDenseSearch
