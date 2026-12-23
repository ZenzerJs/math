import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_4_1_3_0 : CutState := ⟨13,[6145,9232,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529]),(false,[1057]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[292,8228]),(false,[324,2116]),(false,[592,2128,4176]),(false,[1120])],1,10⟩
theorem w2437_empty_6_1_0_4_1_3_0 : frontier 4 6 w2437_state_6_1_0_4_1_3_0 = [] := by decide +kernel
theorem w2437_closed_6_1_0_4_1_3_0 : cutEval 4 w2437_state_6_1_0_4_1_3_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_6_1_0_4_1_3_0]
  rfl
#print axioms w2437_closed_6_1_0_4_1_3_0
end ShanDenseSearch
