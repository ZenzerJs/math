import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_4_1_0
import Fano2437_6_0_2_4_1_1
import Fano2437_6_0_2_4_1_2
import Fano2437_6_0_2_4_1_3
import Fano2437_6_0_2_4_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_4_1 : CutState := ⟨15,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],3,10⟩
theorem w2437_kids_6_0_2_4_1 : frontier 4 1 w2437_state_6_0_2_4_1 = [w2437_state_6_0_2_4_1_0,w2437_state_6_0_2_4_1_1,w2437_state_6_0_2_4_1_2,w2437_state_6_0_2_4_1_3,w2437_state_6_0_2_4_1_4] := by decide +kernel
theorem w2437_closed_6_0_2_4_1 : cutEval 4 w2437_state_6_0_2_4_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_4_1]
  simp [w2437_closed_6_0_2_4_1_0,w2437_closed_6_0_2_4_1_1,w2437_closed_6_0_2_4_1_2,w2437_closed_6_0_2_4_1_3,w2437_closed_6_0_2_4_1_4]
#print axioms w2437_closed_6_0_2_4_1
end ShanDenseSearch
