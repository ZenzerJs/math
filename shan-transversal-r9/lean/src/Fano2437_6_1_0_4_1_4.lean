import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1_4 : CutState := ⟨14,[9248,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10244,10248,10256]),(false,[529,1041,2065,4113]),(false,[161,4129]),(false,[138,1034,8202]),(false,[530]),(false,[162,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,4132]),(false,[324,2116,8260]),(false,[592]),(false,[224,4192])],2,10⟩
theorem w2437_empty_6_1_0_4_1_4 : frontier 4 3 w2437_state_6_1_0_4_1_4 = [] := by decide +kernel
theorem w2437_closed_6_1_0_4_1_4 : cutEval 4 w2437_state_6_1_0_4_1_4 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_1_0_4_1_4]
  rfl
#print axioms w2437_closed_6_1_0_4_1_4
end ShanDenseSearch
