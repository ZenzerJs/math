import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block33
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_3_1_2_1_2 : CutState := ⟨11,[8209,10272,9224,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[266,2058,4106]),(false,[2066]),(false,[4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[]),(false,[1060]),(false,[8260]),(false,[336]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_1_3_1_2_1_2 : frontier 4 3 f2436_state_r8_0_1_3_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_2_1_2 : cutEval 4 f2436_state_r8_0_1_3_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_3_1_2_1_2]
  rfl
def f2436_state_r8_0_1_3_1_2_1_3 : CutState := ⟨11,[10272,9224,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[2066]),(false,[4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_3_1_2_1_3 : frontier 4 3 f2436_state_r8_0_1_3_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_2_1_3 : cutEval 4 f2436_state_r8_0_1_3_1_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_3_1_2_1_3]
  rfl
def f2436_state_r8_0_1_3_1_2_1 : CutState := ⟨12,[10272,9224,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[2066]),(false,[4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_3_1_2_1 : frontier 4 1 f2436_state_r8_0_1_3_1_2_1 = [f2436_state_r8_0_1_3_1_2_1_0, f2436_state_r8_0_1_3_1_2_1_1, f2436_state_r8_0_1_3_1_2_1_2, f2436_state_r8_0_1_3_1_2_1_3] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_2_1 : cutEval 4 f2436_state_r8_0_1_3_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_2_1]
  simp [f2436_done_r8_0_1_3_1_2_1_0, f2436_done_r8_0_1_3_1_2_1_1, f2436_done_r8_0_1_3_1_2_1_2, f2436_done_r8_0_1_3_1_2_1_3]
def f2436_state_r8_0_1_3_1_2_2 : CutState := ⟨12,[9224,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_1_2_2 : frontier 4 1 f2436_state_r8_0_1_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_2_2 : cutEval 4 f2436_state_r8_0_1_3_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_2_2]
  rfl
def f2436_state_r8_0_1_3_1_2 : CutState := ⟨13,[9224,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_1_2 : frontier 4 1 f2436_state_r8_0_1_3_1_2 = [f2436_state_r8_0_1_3_1_2_0, f2436_state_r8_0_1_3_1_2_1, f2436_state_r8_0_1_3_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_2 : cutEval 4 f2436_state_r8_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_2]
  simp [f2436_done_r8_0_1_3_1_2_0, f2436_done_r8_0_1_3_1_2_1, f2436_done_r8_0_1_3_1_2_2]
def f2436_state_r8_0_1_3_1_3 : CutState := ⟨13,[9232,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[1060]),(false,[8260]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_1_3 : frontier 4 1 f2436_state_r8_0_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_3 : cutEval 4 f2436_state_r8_0_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_3]
  rfl
def f2436_state_r8_0_1_3_1_4 : CutState := ⟨13,[9248,8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,8209]),(false,[161,545,4129]),(false,[266,1034,2058,4106]),(false,[]),(false,[2082,4130]),(false,[2114,4162]),(false,[268,1036,4108,8204]),(false,[1044,8212]),(false,[]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_3_1_4 : frontier 4 1 f2436_state_r8_0_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_4 : cutEval 4 f2436_state_r8_0_1_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_4]
  rfl
def f2436_state_r8_0_1_3_1_5 : CutState := ⟨13,[8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_3_1_5 : frontier 4 1 f2436_state_r8_0_1_3_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_1_5 : cutEval 4 f2436_state_r8_0_1_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1_5]
  rfl
end ShanDenseSearch
