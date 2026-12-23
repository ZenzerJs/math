import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_1_2_4_2_0
import Fano2437_0_1_2_4_2_1
import Fano2437_0_1_2_4_2_2
import Fano2437_0_1_2_4_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_4_2 : CutState := ⟨15,[4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[6145,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,10⟩
theorem w2437_kids_0_1_2_4_2 : frontier 4 1 w2437_state_0_1_2_4_2 = [w2437_state_0_1_2_4_2_0,w2437_state_0_1_2_4_2_1,w2437_state_0_1_2_4_2_2,w2437_state_0_1_2_4_2_3] := by decide +kernel
theorem w2437_closed_0_1_2_4_2 : cutEval 4 w2437_state_0_1_2_4_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_1_2_4_2]
  simp [w2437_closed_0_1_2_4_2_0,w2437_closed_0_1_2_4_2_1,w2437_closed_0_1_2_4_2_2,w2437_closed_0_1_2_4_2_3]
#print axioms w2437_closed_0_1_2_4_2
end ShanDenseSearch
