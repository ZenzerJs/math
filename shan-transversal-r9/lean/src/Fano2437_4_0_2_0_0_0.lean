import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_2_0_0_0 : CutState := ⟨14,[8708,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[1042,8210]),(false,[1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_empty_4_0_2_0_0_0 : frontier 4 2 w2437_state_4_0_2_0_0_0 = [] := by decide +kernel
theorem w2437_closed_4_0_2_0_0_0 : cutEval 4 w2437_state_4_0_2_0_0_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_4_0_2_0_0_0]
  rfl
#print axioms w2437_closed_4_0_2_0_0_0
end ShanDenseSearch
