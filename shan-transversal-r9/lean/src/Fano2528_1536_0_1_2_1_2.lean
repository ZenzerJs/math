import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_2_1_2 : CutState := ⟨18,[8720,4610,2568,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6160,6176]),(true,[10242,10244,10272]),(false,[137,1033,4105]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,1034]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[1096]),(false,[2128]),(false,[])],3,11⟩
theorem w2528_empty_1536_0_1_2_1_2 : frontier 4 3 w2528_state_1536_0_1_2_1_2 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_2_1_2 : cutEval 4 w2528_state_1536_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 3,w2528_empty_1536_0_1_2_1_2]
  rfl
#print axioms w2528_closed_1536_0_1_2_1_2
end ShanDenseSearch
