import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_3_3_2 : CutState := ⟨14,[9220,8736,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[1042,8210]),(false,[]),(false,[322,8258]),(false,[140,524,2060,4108]),(false,[]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[2144])],2,10⟩
theorem w2437_empty_5_0_2_3_3_2 : frontier 4 2 w2437_state_5_0_2_3_3_2 = [] := by decide +kernel
theorem w2437_closed_5_0_2_3_3_2 : cutEval 4 w2437_state_5_0_2_3_3_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_5_0_2_3_3_2]
  rfl
#print axioms w2437_closed_5_0_2_3_3_2
end ShanDenseSearch
