import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_2_4_0_1_2_0
import Fano2437_3_1_2_4_0_1_2_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_2_4_0_1_2 : CutState := ⟨13,[9232,8708,4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241]),(false,[145,273,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[352,1120,8288])],1,10⟩
theorem w2437_kids_3_1_2_4_0_1_2 : frontier 4 1 w2437_state_3_1_2_4_0_1_2 = [w2437_state_3_1_2_4_0_1_2_0,w2437_state_3_1_2_4_0_1_2_1] := by decide +kernel
theorem w2437_closed_3_1_2_4_0_1_2 : cutEval 4 w2437_state_3_1_2_4_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_2_4_0_1_2]
  simp [w2437_closed_3_1_2_4_0_1_2_0,w2437_closed_3_1_2_4_0_1_2_1]
#print axioms w2437_closed_3_1_2_4_0_1_2
end ShanDenseSearch
