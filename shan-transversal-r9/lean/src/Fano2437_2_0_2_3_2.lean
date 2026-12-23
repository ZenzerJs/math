import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_3_2 : CutState := ⟨15,[8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],3,10⟩
theorem w2437_empty_2_0_2_3_2 : frontier 4 4 w2437_state_2_0_2_3_2 = [] := by decide +kernel
theorem w2437_closed_2_0_2_3_2 : cutEval 4 w2437_state_2_0_2_3_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_2_3_2]
  rfl
#print axioms w2437_closed_2_0_2_3_2
end ShanDenseSearch
