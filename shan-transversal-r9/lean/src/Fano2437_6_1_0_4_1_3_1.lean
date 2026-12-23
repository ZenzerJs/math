import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1_3_1 : CutState := ⟨13,[6160,9232,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529]),(false,[1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[162]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[292]),(false,[324,2116,8260]),(false,[592]),(false,[])],1,10⟩
theorem w2437_empty_6_1_0_4_1_3_1 : frontier 4 2 w2437_state_6_1_0_4_1_3_1 = [] := by decide +kernel
theorem w2437_closed_6_1_0_4_1_3_1 : cutEval 4 w2437_state_6_1_0_4_1_3_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_6_1_0_4_1_3_1]
  rfl
#print axioms w2437_closed_6_1_0_4_1_3_1
end ShanDenseSearch
