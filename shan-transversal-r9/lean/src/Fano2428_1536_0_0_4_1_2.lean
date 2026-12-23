import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_4_1_2 : CutState := ⟨18,[8720,4616,2592,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6160]),(true,[10244,10248]),(false,[137,1033,8201]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[193,1089,8257]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[2128,4176]),(false,[1120])],3,10⟩
theorem w2428_empty_1536_0_0_4_1_2 : frontier 4 4 w2428_state_1536_0_0_4_1_2 = [] := by decide +kernel
theorem w2428_closed_1536_0_0_4_1_2 : cutEval 4 w2428_state_1536_0_0_4_1_2 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_0_4_1_2]
  rfl
#print axioms w2428_closed_1536_0_0_4_1_2
end ShanDenseSearch
