import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_0_2_3 : CutState := ⟨18,[8720,4640,2562,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6148,6152,6160]),(true,[10244,10248,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,4113]),(false,[161,1057,8225]),(false,[]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[2116]),(false,[584,1096]),(false,[208,1104,2128,4176]),(false,[1120,8288])],3,10⟩
theorem w2428_empty_1536_0_0_0_2_3 : frontier 4 4 w2428_state_1536_0_0_0_2_3 = [] := by decide +kernel
theorem w2428_closed_1536_0_0_0_2_3 : cutEval 4 w2428_state_1536_0_0_0_2_3 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_0_0_2_3]
  rfl
#print axioms w2428_closed_1536_0_0_0_2_3
end ShanDenseSearch
