import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_1_1_1 : CutState := ⟨18,[8720,4616,2564,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6160,6176]),(true,[10248,10272]),(false,[137,1033,8201]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,8260]),(false,[1096,8264]),(false,[208,1104,2128,4176]),(false,[608,1120])],3,10⟩
theorem w2428_empty_1536_0_0_1_1_1 : frontier 4 4 w2428_state_1536_0_0_1_1_1 = [] := by decide +kernel
theorem w2428_closed_1536_0_0_1_1_1 : cutEval 4 w2428_state_1536_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_0_1_1_1]
  rfl
#print axioms w2428_closed_1536_0_0_1_1_1
end ShanDenseSearch
