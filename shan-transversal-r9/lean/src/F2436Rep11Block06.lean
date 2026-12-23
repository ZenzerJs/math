import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block05
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_0_3_1_1_4 : CutState := ⟨12,[8708,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_3_1_1_4 : frontier 4 1 f2436_state_r11_0_0_3_1_1_4 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_1_4 : cutEval 4 f2436_state_r11_0_0_3_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_1_4]
  rfl
def f2436_state_r11_0_0_3_1_1 : CutState := ⟨13,[8708,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_3_1_1 : frontier 4 1 f2436_state_r11_0_0_3_1_1 = [f2436_state_r11_0_0_3_1_1_0, f2436_state_r11_0_0_3_1_1_1, f2436_state_r11_0_0_3_1_1_2, f2436_state_r11_0_0_3_1_1_3, f2436_state_r11_0_0_3_1_1_4] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_1 : cutEval 4 f2436_state_r11_0_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_1]
  simp [f2436_done_r11_0_0_3_1_1_0, f2436_done_r11_0_0_3_1_1_1, f2436_done_r11_0_0_3_1_1_2, f2436_done_r11_0_0_3_1_1_3, f2436_done_r11_0_0_3_1_1_4]
def f2436_state_r11_0_0_3_1_2_0 : CutState := ⟨12,[9217,8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084]),(false,[196,324,8260]),(false,[1104]),(false,[2144,4192])],0,11⟩
theorem f2436_children_r11_0_0_3_1_2_0 : frontier 4 4 f2436_state_r11_0_0_3_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2_0 : cutEval 4 f2436_state_r11_0_0_3_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_0_3_1_2_0]
  rfl
def f2436_state_r11_0_0_3_1_2_1 : CutState := ⟨12,[9220,8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[]),(false,[]),(false,[140,268,2060]),(false,[]),(false,[2084]),(false,[196,324,2116]),(false,[1104]),(false,[2144,4192])],0,11⟩
theorem f2436_children_r11_0_0_3_1_2_1 : frontier 4 1 f2436_state_r11_0_0_3_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2_1 : cutEval 4 f2436_state_r11_0_0_3_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_2_1]
  rfl
def f2436_state_r11_0_0_3_1_2_2 : CutState := ⟨12,[9224,8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r11_0_0_3_1_2_2 : frontier 4 4 f2436_state_r11_0_0_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2_2 : cutEval 4 f2436_state_r11_0_0_3_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_0_3_1_2_2]
  rfl
def f2436_state_r11_0_0_3_1_2_3 : CutState := ⟨12,[9232,8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[]),(false,[324,2116,8260]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r11_0_0_3_1_2_3 : frontier 4 1 f2436_state_r11_0_0_3_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2_3 : cutEval 4 f2436_state_r11_0_0_3_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_2_3]
  rfl
def f2436_state_r11_0_0_3_1_2_4 : CutState := ⟨12,[8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_3_1_2_4 : frontier 4 1 f2436_state_r11_0_0_3_1_2_4 = [] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2_4 : cutEval 4 f2436_state_r11_0_0_3_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_2_4]
  rfl
def f2436_state_r11_0_0_3_1_2 : CutState := ⟨13,[8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_3_1_2 : frontier 4 1 f2436_state_r11_0_0_3_1_2 = [f2436_state_r11_0_0_3_1_2_0, f2436_state_r11_0_0_3_1_2_1, f2436_state_r11_0_0_3_1_2_2, f2436_state_r11_0_0_3_1_2_3, f2436_state_r11_0_0_3_1_2_4] := by decide +kernel
theorem f2436_done_r11_0_0_3_1_2 : cutEval 4 f2436_state_r11_0_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_3_1_2]
  simp [f2436_done_r11_0_0_3_1_2_0, f2436_done_r11_0_0_3_1_2_1, f2436_done_r11_0_0_3_1_2_2, f2436_done_r11_0_0_3_1_2_3, f2436_done_r11_0_0_3_1_2_4]
end ShanDenseSearch
