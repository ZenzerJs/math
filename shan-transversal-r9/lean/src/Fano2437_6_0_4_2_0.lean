import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_4_2_0_0
import Fano2437_6_0_4_2_0_1
import Fano2437_6_0_4_2_0_2
import Fano2437_6_0_4_2_0_3
import Fano2437_6_0_4_2_0_4
import Fano2437_6_0_4_2_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_2_0 : CutState := ⟨15,[4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],3,10⟩
theorem w2437_kids_6_0_4_2_0 : frontier 4 1 w2437_state_6_0_4_2_0 = [w2437_state_6_0_4_2_0_0,w2437_state_6_0_4_2_0_1,w2437_state_6_0_4_2_0_2,w2437_state_6_0_4_2_0_3,w2437_state_6_0_4_2_0_4,w2437_state_6_0_4_2_0_5] := by decide +kernel
theorem w2437_closed_6_0_4_2_0 : cutEval 4 w2437_state_6_0_4_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_4_2_0]
  simp [w2437_closed_6_0_4_2_0_0,w2437_closed_6_0_4_2_0_1,w2437_closed_6_0_4_2_0_2,w2437_closed_6_0_4_2_0_3,w2437_closed_6_0_4_2_0_4,w2437_closed_6_0_4_2_0_5]
#print axioms w2437_closed_6_0_4_2_0
end ShanDenseSearch
