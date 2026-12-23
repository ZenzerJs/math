import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_2_0_3_0
import Fano2437_2_0_2_0_3_1
import Fano2437_2_0_2_0_3_2
import Fano2437_2_0_2_0_3_3
import Fano2437_2_0_2_0_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_0_3 : CutState := ⟨15,[8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],3,10⟩
theorem w2437_kids_2_0_2_0_3 : frontier 4 1 w2437_state_2_0_2_0_3 = [w2437_state_2_0_2_0_3_0,w2437_state_2_0_2_0_3_1,w2437_state_2_0_2_0_3_2,w2437_state_2_0_2_0_3_3,w2437_state_2_0_2_0_3_4] := by decide +kernel
theorem w2437_closed_2_0_2_0_3 : cutEval 4 w2437_state_2_0_2_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_2_0_3]
  simp [w2437_closed_2_0_2_0_3_0,w2437_closed_2_0_2_0_3_1,w2437_closed_2_0_2_0_3_2,w2437_closed_2_0_2_0_3_3,w2437_closed_2_0_2_0_3_4]
#print axioms w2437_closed_2_0_2_0_3
end ShanDenseSearch
