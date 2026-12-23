import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_1_3_3_0 : CutState := ⟨18,[8705,4616,2576,8456,2305,7,56,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6176]),(true,[10242,10244,10272]),(false,[137,1033]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[193,1089,4161]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[2120]),(false,[208,1104]),(false,[])],3,10⟩
theorem w2428_empty_1536_0_1_3_3_0 : frontier 4 3 w2428_state_1536_0_1_3_3_0 = [] := by decide +kernel
theorem w2428_closed_1536_0_1_3_3_0 : cutEval 4 w2428_state_1536_0_1_3_3_0 = false := by
  rw [← frontier_correct 4 3,w2428_empty_1536_0_1_3_3_0]
  rfl
#print axioms w2428_closed_1536_0_1_3_3_0
end ShanDenseSearch
