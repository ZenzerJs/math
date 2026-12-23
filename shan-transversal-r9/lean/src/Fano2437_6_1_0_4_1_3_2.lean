import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1_3_2 : CutState := ⟨13,[9232,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,2065,4113]),(false,[1057,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[292,8228]),(false,[324,2116,8260]),(false,[592,2128,4176]),(false,[1120])],2,10⟩
theorem w2437_empty_6_1_0_4_1_3_2 : frontier 4 1 w2437_state_6_1_0_4_1_3_2 = [] := by decide +kernel
theorem w2437_closed_6_1_0_4_1_3_2 : cutEval 4 w2437_state_6_1_0_4_1_3_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_6_1_0_4_1_3_2]
  rfl
#print axioms w2437_closed_6_1_0_4_1_3_2
end ShanDenseSearch
