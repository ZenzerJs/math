import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_0_1_4 : CutState := ⟨18,[4624,2562,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116]),(false,[200,584,1096,2120,4168]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem w2528_empty_1536_0_0_0_1_4 : frontier 4 1 w2528_state_1536_0_0_0_1_4 = [] := by decide +kernel
theorem w2528_closed_1536_0_0_0_1_4 : cutEval 4 w2528_state_1536_0_0_0_1_4 = false := by
  rw [← frontier_correct 4 1,w2528_empty_1536_0_0_0_1_4]
  rfl
#print axioms w2528_closed_1536_0_0_0_1_4
end ShanDenseSearch
