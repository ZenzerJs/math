import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_1_0_1_1 : CutState := ⟨18,[8720,4612,2562,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9248]),(true,[6152,6160,6176]),(true,[10244,10272]),(false,[137,521,1033,4105]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034,4106]),(false,[146,274,1042,4114]),(false,[162,290,1058,4130,8226]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[164,292,1060,2084,8228]),(false,[2116]),(false,[584,1096]),(false,[208,336,1104,2128]),(false,[1120,8288])],3,10⟩
theorem w2428_empty_1536_0_1_0_1_1 : frontier 4 4 w2428_state_1536_0_1_0_1_1 = [] := by decide +kernel
theorem w2428_closed_1536_0_1_0_1_1 : cutEval 4 w2428_state_1536_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 4,w2428_empty_1536_0_1_0_1_1]
  rfl
#print axioms w2428_closed_1536_0_1_0_1_1
end ShanDenseSearch
