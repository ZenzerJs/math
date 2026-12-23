import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_3_4_0_0_0
import Fano2437_4_0_3_4_0_0_1
import Fano2437_4_0_3_4_0_0_2
import Fano2437_4_0_3_4_0_0_3
import Fano2437_4_0_3_4_0_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_4_0_0 : CutState := ⟨14,[8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6152,6160]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_kids_4_0_3_4_0_0 : frontier 4 1 w2437_state_4_0_3_4_0_0 = [w2437_state_4_0_3_4_0_0_0,w2437_state_4_0_3_4_0_0_1,w2437_state_4_0_3_4_0_0_2,w2437_state_4_0_3_4_0_0_3,w2437_state_4_0_3_4_0_0_4] := by decide +kernel
theorem w2437_closed_4_0_3_4_0_0 : cutEval 4 w2437_state_4_0_3_4_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_3_4_0_0]
  simp [w2437_closed_4_0_3_4_0_0_0,w2437_closed_4_0_3_4_0_0_1,w2437_closed_4_0_3_4_0_0_2,w2437_closed_4_0_3_4_0_0_3,w2437_closed_4_0_3_4_0_0_4]
#print axioms w2437_closed_4_0_3_4_0_0
end ShanDenseSearch
