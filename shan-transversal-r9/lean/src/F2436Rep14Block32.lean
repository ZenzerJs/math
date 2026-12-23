import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_3_3_0_3 : CutState := ⟨12,[10272,8705,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[162,290,4130]),(false,[8258]),(false,[140,1036,2060]),(false,[8212]),(false,[164,292,4132]),(false,[8260]),(false,[]),(false,[224])],0,11⟩
theorem f2436_children_r14_0_2_3_3_0_3 : frontier 4 4 f2436_state_r14_0_2_3_3_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_0_3 : cutEval 4 f2436_state_r14_0_2_3_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_3_3_0_3]
  rfl
def f2436_state_r14_0_2_3_3_0_4 : CutState := ⟨12,[8705,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r14_0_2_3_3_0_4 : frontier 4 1 f2436_state_r14_0_2_3_3_0_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_0_4 : cutEval 4 f2436_state_r14_0_2_3_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_0_4]
  rfl
def f2436_state_r14_0_2_3_3_0 : CutState := ⟨13,[8705,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r14_0_2_3_3_0 : frontier 4 1 f2436_state_r14_0_2_3_3_0 = [f2436_state_r14_0_2_3_3_0_0, f2436_state_r14_0_2_3_3_0_1, f2436_state_r14_0_2_3_3_0_2, f2436_state_r14_0_2_3_3_0_3, f2436_state_r14_0_2_3_3_0_4] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_0 : cutEval 4 f2436_state_r14_0_2_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_0]
  simp [f2436_done_r14_0_2_3_3_0_0, f2436_done_r14_0_2_3_3_0_1, f2436_done_r14_0_2_3_3_0_2, f2436_done_r14_0_2_3_3_0_3, f2436_done_r14_0_2_3_3_0_4]
def f2436_state_r14_0_2_3_3_1_0 : CutState := ⟨12,[10244,8706,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[290,2082]),(false,[322,2114]),(false,[140,1036]),(false,[532,1044]),(false,[]),(false,[]),(false,[1104]),(false,[224])],0,11⟩
theorem f2436_children_r14_0_2_3_3_1_0 : frontier 4 1 f2436_state_r14_0_2_3_3_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_1_0 : cutEval 4 f2436_state_r14_0_2_3_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_1_0]
  rfl
def f2436_state_r14_0_2_3_3_1_1 : CutState := ⟨12,[10256,8706,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,4114]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r14_0_2_3_3_1_1 : frontier 4 5 f2436_state_r14_0_2_3_3_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_1_1 : cutEval 4 f2436_state_r14_0_2_3_3_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_3_3_1_1]
  rfl
def f2436_state_r14_0_2_3_3_1_2 : CutState := ⟨12,[10272,8706,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[]),(false,[8260]),(false,[]),(false,[224])],0,11⟩
theorem f2436_children_r14_0_2_3_3_1_2 : frontier 4 1 f2436_state_r14_0_2_3_3_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_1_2 : cutEval 4 f2436_state_r14_0_2_3_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_1_2]
  rfl
def f2436_state_r14_0_2_3_3_1_3 : CutState := ⟨12,[8706,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r14_0_2_3_3_1_3 : frontier 4 1 f2436_state_r14_0_2_3_3_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_1_3 : cutEval 4 f2436_state_r14_0_2_3_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_1_3]
  rfl
def f2436_state_r14_0_2_3_3_1 : CutState := ⟨13,[8706,4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r14_0_2_3_3_1 : frontier 4 1 f2436_state_r14_0_2_3_3_1 = [f2436_state_r14_0_2_3_3_1_0, f2436_state_r14_0_2_3_3_1_1, f2436_state_r14_0_2_3_3_1_2, f2436_state_r14_0_2_3_3_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_3_3_1 : cutEval 4 f2436_state_r14_0_2_3_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_3_1]
  simp [f2436_done_r14_0_2_3_3_1_0, f2436_done_r14_0_2_3_3_1_1, f2436_done_r14_0_2_3_3_1_2, f2436_done_r14_0_2_3_3_1_3]
end ShanDenseSearch
