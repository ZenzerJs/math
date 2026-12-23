import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_0_1_3 : CutState := ⟨14,[9248,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10241,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[224,352,2144])],2,10⟩
theorem w2437_empty_2_1_2_0_1_3 : frontier 4 6 w2437_state_2_1_2_0_1_3 = [] := by decide +kernel
theorem w2437_closed_2_1_2_0_1_3 : cutEval 4 w2437_state_2_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 6,w2437_empty_2_1_2_0_1_3]
  rfl
#print axioms w2437_closed_2_1_2_0_1_3
end ShanDenseSearch
