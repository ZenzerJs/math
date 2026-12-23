import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_1_0_1_2_4 : CutState := ⟨13,[8736,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,10⟩
theorem w2437_empty_4_0_1_0_1_2_4 : frontier 4 1 w2437_state_4_0_1_0_1_2_4 = [] := by decide +kernel
theorem w2437_closed_4_0_1_0_1_2_4 : cutEval 4 w2437_state_4_0_1_0_1_2_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_1_0_1_2_4]
  rfl
#print axioms w2437_closed_4_0_1_0_1_2_4
end ShanDenseSearch
