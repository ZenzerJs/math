import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_3_3_2 : CutState := ⟨18,[8708,4616,2576,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6176]),(true,[10242,10272]),(false,[137,1033]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,1089,8257]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[2120]),(false,[208,1104]),(false,[])],3,11⟩
theorem w2528_empty_1536_0_1_3_3_2 : frontier 4 4 w2528_state_1536_0_1_3_3_2 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_3_3_2 : cutEval 4 w2528_state_1536_0_1_3_3_2 = false := by
  rw [← frontier_correct 4 4,w2528_empty_1536_0_1_3_3_2]
  rfl
#print axioms w2528_closed_1536_0_1_3_3_2
end ShanDenseSearch
