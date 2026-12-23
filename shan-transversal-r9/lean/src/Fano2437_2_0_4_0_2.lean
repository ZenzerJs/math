import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_4_0_2_0
import Fano2437_2_0_4_0_2_1
import Fano2437_2_0_4_0_2_2
import Fano2437_2_0_4_0_2_3
import Fano2437_2_0_4_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_0_2 : CutState := ⟨15,[8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,1120])],3,10⟩
theorem w2437_kids_2_0_4_0_2 : frontier 4 1 w2437_state_2_0_4_0_2 = [w2437_state_2_0_4_0_2_0,w2437_state_2_0_4_0_2_1,w2437_state_2_0_4_0_2_2,w2437_state_2_0_4_0_2_3,w2437_state_2_0_4_0_2_4] := by decide +kernel
theorem w2437_closed_2_0_4_0_2 : cutEval 4 w2437_state_2_0_4_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_4_0_2]
  simp [w2437_closed_2_0_4_0_2_0,w2437_closed_2_0_4_0_2_1,w2437_closed_2_0_4_0_2_2,w2437_closed_2_0_4_0_2_3,w2437_closed_2_0_4_0_2_4]
#print axioms w2437_closed_2_0_4_0_2
end ShanDenseSearch
