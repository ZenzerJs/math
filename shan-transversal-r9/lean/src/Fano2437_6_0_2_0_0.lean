import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_0_0_0
import Fano2437_6_0_2_0_0_1
import Fano2437_6_0_2_0_0_2
import Fano2437_6_0_2_0_0_3
import Fano2437_6_0_2_0_0_4
import Fano2437_6_0_2_0_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_0_0 : CutState := ⟨15,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_kids_6_0_2_0_0 : frontier 4 1 w2437_state_6_0_2_0_0 = [w2437_state_6_0_2_0_0_0,w2437_state_6_0_2_0_0_1,w2437_state_6_0_2_0_0_2,w2437_state_6_0_2_0_0_3,w2437_state_6_0_2_0_0_4,w2437_state_6_0_2_0_0_5] := by decide +kernel
theorem w2437_closed_6_0_2_0_0 : cutEval 4 w2437_state_6_0_2_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_0_0]
  simp [w2437_closed_6_0_2_0_0_0,w2437_closed_6_0_2_0_0_1,w2437_closed_6_0_2_0_0_2,w2437_closed_6_0_2_0_0_3,w2437_closed_6_0_2_0_0_4,w2437_closed_6_0_2_0_0_5]
#print axioms w2437_closed_6_0_2_0_0
end ShanDenseSearch
