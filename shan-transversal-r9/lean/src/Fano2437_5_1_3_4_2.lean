import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_3_4_2_0
import Fano2437_5_1_3_4_2_1
import Fano2437_5_1_3_4_2_2
import Fano2437_5_1_3_4_2_3
import Fano2437_5_1_3_4_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_4_2 : CutState := ⟨15,[8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,10⟩
theorem w2437_kids_5_1_3_4_2 : frontier 4 1 w2437_state_5_1_3_4_2 = [w2437_state_5_1_3_4_2_0,w2437_state_5_1_3_4_2_1,w2437_state_5_1_3_4_2_2,w2437_state_5_1_3_4_2_3,w2437_state_5_1_3_4_2_4] := by decide +kernel
theorem w2437_closed_5_1_3_4_2 : cutEval 4 w2437_state_5_1_3_4_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_3_4_2]
  simp [w2437_closed_5_1_3_4_2_0,w2437_closed_5_1_3_4_2_1,w2437_closed_5_1_3_4_2_2,w2437_closed_5_1_3_4_2_3,w2437_closed_5_1_3_4_2_4]
#print axioms w2437_closed_5_1_3_4_2
end ShanDenseSearch
