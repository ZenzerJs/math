import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_0_3_1 : CutState := ⟨15,[4616,1568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176]),(false,[224,2144,4192])],3,10⟩
theorem w2437_empty_7_0_0_3_1 : frontier 4 4 w2437_state_7_0_0_3_1 = [] := by decide +kernel
theorem w2437_closed_7_0_0_3_1 : cutEval 4 w2437_state_7_0_0_3_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_0_0_3_1]
  rfl
#print axioms w2437_closed_7_0_0_3_1
end ShanDenseSearch
