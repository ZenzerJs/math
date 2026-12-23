import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_1_3_0_1_0
import Fano2437_2_1_3_0_1_1
import Fano2437_2_1_3_0_1_2
import Fano2437_2_1_3_0_1_3
import Fano2437_2_1_3_0_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_3_0_1 : CutState := ⟨15,[8708,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_kids_2_1_3_0_1 : frontier 4 1 w2437_state_2_1_3_0_1 = [w2437_state_2_1_3_0_1_0,w2437_state_2_1_3_0_1_1,w2437_state_2_1_3_0_1_2,w2437_state_2_1_3_0_1_3,w2437_state_2_1_3_0_1_4] := by decide +kernel
theorem w2437_closed_2_1_3_0_1 : cutEval 4 w2437_state_2_1_3_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_1_3_0_1]
  simp [w2437_closed_2_1_3_0_1_0,w2437_closed_2_1_3_0_1_1,w2437_closed_2_1_3_0_1_2,w2437_closed_2_1_3_0_1_3,w2437_closed_2_1_3_0_1_4]
#print axioms w2437_closed_2_1_3_0_1
end ShanDenseSearch
