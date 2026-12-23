import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block14
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_1_2_1_2 : CutState := ⟨12,[6148,9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,2066,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_1_2_1_2 : frontier 4 1 f2436_state_r6_0_2_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_1_2 : cutEval 4 f2436_state_r6_0_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_2_1_2]
  rfl
def f2436_state_r6_0_2_1_2_1 : CutState := ⟨13,[6148,9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,2066,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_1_2_1 : frontier 4 1 f2436_state_r6_0_2_1_2_1 = [f2436_state_r6_0_2_1_2_1_0, f2436_state_r6_0_2_1_2_1_1, f2436_state_r6_0_2_1_2_1_2] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_1 : cutEval 4 f2436_state_r6_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_2_1]
  simp [f2436_done_r6_0_2_1_2_1_0, f2436_done_r6_0_2_1_2_1_1, f2436_done_r6_0_2_1_2_1_2]
def f2436_state_r6_0_2_1_2_2 : CutState := ⟨13,[9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_1_2_2 : frontier 4 1 f2436_state_r6_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_2 : cutEval 4 f2436_state_r6_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_2_2]
  rfl
def f2436_state_r6_0_2_1_2 : CutState := ⟨14,[9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_1_2 : frontier 4 1 f2436_state_r6_0_2_1_2 = [f2436_state_r6_0_2_1_2_0, f2436_state_r6_0_2_1_2_1, f2436_state_r6_0_2_1_2_2] := by decide +kernel
theorem f2436_done_r6_0_2_1_2 : cutEval 4 f2436_state_r6_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_2]
  simp [f2436_done_r6_0_2_1_2_0, f2436_done_r6_0_2_1_2_1, f2436_done_r6_0_2_1_2_2]
def f2436_state_r6_0_2_1_3 : CutState := ⟨14,[9232,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_1_3 : frontier 4 2 f2436_state_r6_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_3 : cutEval 4 f2436_state_r6_0_2_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_2_1_3]
  rfl
def f2436_state_r6_0_2_1_4 : CutState := ⟨14,[9248,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548]),(false,[8260]),(false,[592]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_1_4 : frontier 4 2 f2436_state_r6_0_2_1_4 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_4 : cutEval 4 f2436_state_r6_0_2_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_2_1_4]
  rfl
def f2436_state_r6_0_2_1_5 : CutState := ⟨14,[8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_0_2_1_5 : frontier 4 1 f2436_state_r6_0_2_1_5 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_5 : cutEval 4 f2436_state_r6_0_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_5]
  rfl
def f2436_state_r6_0_2_1 : CutState := ⟨15,[8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_0_2_1 : frontier 4 1 f2436_state_r6_0_2_1 = [f2436_state_r6_0_2_1_0, f2436_state_r6_0_2_1_1, f2436_state_r6_0_2_1_2, f2436_state_r6_0_2_1_3, f2436_state_r6_0_2_1_4, f2436_state_r6_0_2_1_5] := by decide +kernel
theorem f2436_done_r6_0_2_1 : cutEval 4 f2436_state_r6_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1]
  simp [f2436_done_r6_0_2_1_0, f2436_done_r6_0_2_1_1, f2436_done_r6_0_2_1_2, f2436_done_r6_0_2_1_3, f2436_done_r6_0_2_1_4, f2436_done_r6_0_2_1_5]
end ShanDenseSearch
