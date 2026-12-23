import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_0_3_0 : CutState := ⟨15,[8706,2576,1537,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_1_0_0_3_0 : frontier 4 8 w2437_state_1_0_0_3_0 = [] := by decide +kernel
theorem w2437_closed_1_0_0_3_0 : cutEval 4 w2437_state_1_0_0_3_0 = false := by
  rw [← frontier_correct 4 8,w2437_empty_1_0_0_3_0]
  rfl
#print axioms w2437_closed_1_0_0_3_0
end ShanDenseSearch
