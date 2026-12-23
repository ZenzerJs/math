import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_0_2_0
import Fano2437_5_0_0_2_1
import Fano2437_5_0_0_2_2
import Fano2437_5_0_0_2_3
import Fano2437_5_0_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_2 : CutState := ⟨16,[2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],4,10⟩
theorem w2437_kids_5_0_0_2 : frontier 4 1 w2437_state_5_0_0_2 = [w2437_state_5_0_0_2_0,w2437_state_5_0_0_2_1,w2437_state_5_0_0_2_2,w2437_state_5_0_0_2_3,w2437_state_5_0_0_2_4] := by decide +kernel
theorem w2437_closed_5_0_0_2 : cutEval 4 w2437_state_5_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_0_2]
  simp [w2437_closed_5_0_0_2_0,w2437_closed_5_0_0_2_1,w2437_closed_5_0_0_2_2,w2437_closed_5_0_0_2_3,w2437_closed_5_0_0_2_4]
#print axioms w2437_closed_5_0_0_2
end ShanDenseSearch
