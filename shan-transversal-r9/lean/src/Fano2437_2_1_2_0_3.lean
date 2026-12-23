import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_0_3 : CutState := ⟨15,[8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6148,6152,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],3,10⟩
theorem w2437_empty_2_1_2_0_3 : frontier 4 4 w2437_state_2_1_2_0_3 = [] := by decide +kernel
theorem w2437_closed_2_1_2_0_3 : cutEval 4 w2437_state_2_1_2_0_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_2_0_3]
  rfl
#print axioms w2437_closed_2_1_2_0_3
end ShanDenseSearch
