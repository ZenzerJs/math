import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_1_0_3_0
import Fano2437_5_0_1_0_3_1
import Fano2437_5_0_1_0_3_2
import Fano2437_5_0_1_0_3_3
import Fano2437_5_0_1_0_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_0_3 : CutState := ⟨15,[8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,10⟩
theorem w2437_kids_5_0_1_0_3 : frontier 4 1 w2437_state_5_0_1_0_3 = [w2437_state_5_0_1_0_3_0,w2437_state_5_0_1_0_3_1,w2437_state_5_0_1_0_3_2,w2437_state_5_0_1_0_3_3,w2437_state_5_0_1_0_3_4] := by decide +kernel
theorem w2437_closed_5_0_1_0_3 : cutEval 4 w2437_state_5_0_1_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_1_0_3]
  simp [w2437_closed_5_0_1_0_3_0,w2437_closed_5_0_1_0_3_1,w2437_closed_5_0_1_0_3_2,w2437_closed_5_0_1_0_3_3,w2437_closed_5_0_1_0_3_4]
#print axioms w2437_closed_5_0_1_0_3
end ShanDenseSearch
