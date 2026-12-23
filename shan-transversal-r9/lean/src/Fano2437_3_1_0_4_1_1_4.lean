import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_4_1_1_4 : CutState := ⟨13,[8708,4616,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,10⟩
theorem w2437_empty_3_1_0_4_1_1_4 : frontier 4 1 w2437_state_3_1_0_4_1_1_4 = [] := by decide +kernel
theorem w2437_closed_3_1_0_4_1_1_4 : cutEval 4 w2437_state_3_1_0_4_1_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_3_1_0_4_1_1_4]
  rfl
#print axioms w2437_closed_3_1_0_4_1_1_4
end ShanDenseSearch
