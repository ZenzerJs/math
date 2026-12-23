import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_1_1_2 : CutState := ⟨18,[8736,4616,2564,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6160,6176]),(true,[10248,10256]),(false,[137,1033,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[1096,8264]),(false,[592,1104]),(false,[224,1120,2144,4192])],3,10⟩
theorem w2428_empty_1536_0_0_1_1_2 : frontier 4 4 w2428_state_1536_0_0_1_1_2 = [] := by decide +kernel
theorem w2428_closed_1536_0_0_1_1_2 : cutEval 4 w2428_state_1536_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_0_1_1_2]
  rfl
#print axioms w2428_closed_1536_0_0_1_1_2
end ShanDenseSearch
