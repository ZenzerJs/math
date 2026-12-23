import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_1_3_1_0_0
import Fano2437_1_0_1_3_1_0_1
import Fano2437_1_0_1_3_1_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3_1_0 : CutState := ⟨14,[9217,8706,2592,1544,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(true,[10244,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,268,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,4176]),(false,[224,1120,4192,8288])],2,10⟩
theorem w2437_kids_1_0_1_3_1_0 : frontier 4 1 w2437_state_1_0_1_3_1_0 = [w2437_state_1_0_1_3_1_0_0,w2437_state_1_0_1_3_1_0_1,w2437_state_1_0_1_3_1_0_2] := by decide +kernel
theorem w2437_closed_1_0_1_3_1_0 : cutEval 4 w2437_state_1_0_1_3_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_1_3_1_0]
  simp [w2437_closed_1_0_1_3_1_0_0,w2437_closed_1_0_1_3_1_0_1,w2437_closed_1_0_1_3_1_0_2]
#print axioms w2437_closed_1_0_1_3_1_0
end ShanDenseSearch
