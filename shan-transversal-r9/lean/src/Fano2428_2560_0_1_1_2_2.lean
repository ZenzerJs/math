import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_2_2 : CutState := ⟨18,[8720,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10244,10272]),(false,[137,4105]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,2068]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[208,1104]),(false,[1120,8288])],3,10⟩
theorem w2428_empty_2560_0_1_1_2_2 : frontier 4 3 w2428_state_2560_0_1_1_2_2 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_2_2 : cutEval 4 w2428_state_2560_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 3,w2428_empty_2560_0_1_1_2_2]
  rfl
#print axioms w2428_closed_2560_0_1_1_2_2
end ShanDenseSearch
