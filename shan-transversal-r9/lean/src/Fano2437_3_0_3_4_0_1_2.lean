import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_0_3_4_0_1_2_0
import Fano2437_3_0_3_4_0_1_2_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_3_4_0_1_2 : CutState := ⟨13,[9224,8708,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,10⟩
theorem w2437_kids_3_0_3_4_0_1_2 : frontier 4 1 w2437_state_3_0_3_4_0_1_2 = [w2437_state_3_0_3_4_0_1_2_0,w2437_state_3_0_3_4_0_1_2_1] := by decide +kernel
theorem w2437_closed_3_0_3_4_0_1_2 : cutEval 4 w2437_state_3_0_3_4_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_0_3_4_0_1_2]
  simp [w2437_closed_3_0_3_4_0_1_2_0,w2437_closed_3_0_3_4_0_1_2_1]
#print axioms w2437_closed_3_0_3_4_0_1_2
end ShanDenseSearch
