import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_3_1_2_1_1 : CutState := ⟨11,[1041,6148,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[266,2058,4106]),(false,[274]),(false,[2082,4130]),(false,[322,2114,4162]),(false,[140,268,524]),(false,[8212]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_3_1_2_1_1 : frontier 4 4 f2436_state_r7_0_4_3_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_1_1 : cutEval 4 f2436_state_r7_0_4_3_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_3_1_2_1_1]
  rfl
def f2436_state_r7_0_4_3_1_2_1_2 : CutState := ⟨11,[4113,6148,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,266,2058,4106]),(false,[274]),(false,[4130]),(false,[194,322,4162]),(false,[140]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_3_1_2_1_2 : frontier 4 3 f2436_state_r7_0_4_3_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_1_2 : cutEval 4 f2436_state_r7_0_4_3_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_4_3_1_2_1_2]
  rfl
def f2436_state_r7_0_4_3_1_2_1_3 : CutState := ⟨11,[8209,6148,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,2058,4106]),(false,[274]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[1044]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_3_1_2_1_3 : frontier 4 4 f2436_state_r7_0_4_3_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_1_3 : cutEval 4 f2436_state_r7_0_4_3_1_2_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_3_1_2_1_3]
  rfl
def f2436_state_r7_0_4_3_1_2_1_4 : CutState := ⟨11,[6148,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[274]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_3_1_2_1_4 : frontier 4 3 f2436_state_r7_0_4_3_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_1_4 : cutEval 4 f2436_state_r7_0_4_3_1_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_4_3_1_2_1_4]
  rfl
def f2436_state_r7_0_4_3_1_2_1 : CutState := ⟨12,[6148,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[274]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_3_1_2_1 : frontier 4 1 f2436_state_r7_0_4_3_1_2_1 = [f2436_state_r7_0_4_3_1_2_1_0, f2436_state_r7_0_4_3_1_2_1_1, f2436_state_r7_0_4_3_1_2_1_2, f2436_state_r7_0_4_3_1_2_1_3, f2436_state_r7_0_4_3_1_2_1_4] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_1 : cutEval 4 f2436_state_r7_0_4_3_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1_2_1]
  simp [f2436_done_r7_0_4_3_1_2_1_0, f2436_done_r7_0_4_3_1_2_1_1, f2436_done_r7_0_4_3_1_2_1_2, f2436_done_r7_0_4_3_1_2_1_3, f2436_done_r7_0_4_3_1_2_1_4]
def f2436_state_r7_0_4_3_1_2_2 : CutState := ⟨12,[6152,9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r7_0_4_3_1_2_2 : frontier 4 3 f2436_state_r7_0_4_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_2 : cutEval 4 f2436_state_r7_0_4_3_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_4_3_1_2_2]
  rfl
def f2436_state_r7_0_4_3_1_2_3 : CutState := ⟨12,[9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_3_1_2_3 : frontier 4 1 f2436_state_r7_0_4_3_1_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2_3 : cutEval 4 f2436_state_r7_0_4_3_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1_2_3]
  rfl
def f2436_state_r7_0_4_3_1_2 : CutState := ⟨13,[9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_3_1_2 : frontier 4 1 f2436_state_r7_0_4_3_1_2 = [f2436_state_r7_0_4_3_1_2_0, f2436_state_r7_0_4_3_1_2_1, f2436_state_r7_0_4_3_1_2_2, f2436_state_r7_0_4_3_1_2_3] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_2 : cutEval 4 f2436_state_r7_0_4_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1_2]
  simp [f2436_done_r7_0_4_3_1_2_0, f2436_done_r7_0_4_3_1_2_1, f2436_done_r7_0_4_3_1_2_2, f2436_done_r7_0_4_3_1_2_3]
end ShanDenseSearch
