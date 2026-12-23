import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_0_2_1 : CutState := ⟨15,[8708,2568,1537,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_1_0_0_2_1 : frontier 4 4 w2437_state_1_0_0_2_1 = [] := by decide +kernel
theorem w2437_closed_1_0_0_2_1 : cutEval 4 w2437_state_1_0_0_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_0_2_1]
  rfl
#print axioms w2437_closed_1_0_0_2_1
end ShanDenseSearch
