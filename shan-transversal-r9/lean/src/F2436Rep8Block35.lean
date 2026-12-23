import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block33
import F2436Rep8Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_3_1 : CutState := ⟨14,[8706,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_3_1 : frontier 4 1 f2436_state_r8_0_1_3_1 = [f2436_state_r8_0_1_3_1_0, f2436_state_r8_0_1_3_1_1, f2436_state_r8_0_1_3_1_2, f2436_state_r8_0_1_3_1_3, f2436_state_r8_0_1_3_1_4, f2436_state_r8_0_1_3_1_5] := by decide +kernel
theorem f2436_done_r8_0_1_3_1 : cutEval 4 f2436_state_r8_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_1]
  simp [f2436_done_r8_0_1_3_1_0, f2436_done_r8_0_1_3_1_1, f2436_done_r8_0_1_3_1_2, f2436_done_r8_0_1_3_1_3, f2436_done_r8_0_1_3_1_4, f2436_done_r8_0_1_3_1_5]
def f2436_state_r8_0_1_3_2_0 : CutState := ⟨13,[9217,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_2_0 : frontier 4 6 f2436_state_r8_0_1_3_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_0 : cutEval 4 f2436_state_r8_0_1_3_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_1_3_2_0]
  rfl
def f2436_state_r8_0_1_3_2_1_0 : CutState := ⟨12,[10256,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[148,276,1044]),(false,[]),(false,[324,8260]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r8_0_1_3_2_1_0 : frontier 4 1 f2436_state_r8_0_1_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_0 : cutEval 4 f2436_state_r8_0_1_3_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_2_1_0]
  rfl
def f2436_state_r8_0_1_3_2_1_1_0 : CutState := ⟨11,[145,10272,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,266,2058,4106]),(false,[2066]),(false,[546,4130]),(false,[4162]),(false,[268,1036,4108]),(false,[276,8212]),(false,[1060]),(false,[324,8260]),(false,[8272]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_1_3_2_1_1_0 : frontier 4 4 f2436_state_r8_0_1_3_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_1_0 : cutEval 4 f2436_state_r8_0_1_3_2_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_3_2_1_1_0]
  rfl
def f2436_state_r8_0_1_3_2_1_1_1 : CutState := ⟨11,[1041,10272,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,2058]),(false,[2066]),(false,[546,4130]),(false,[2114]),(false,[268,1036]),(false,[276,8212]),(false,[1060]),(false,[324,8260]),(false,[8272]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_1_3_2_1_1_1 : frontier 4 3 f2436_state_r8_0_1_3_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_1_1 : cutEval 4 f2436_state_r8_0_1_3_2_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_3_2_1_1_1]
  rfl
def f2436_state_r8_0_1_3_2_1_1_2 : CutState := ⟨11,[8209,10272,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[266,2058,4106]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[276]),(false,[1060]),(false,[324,8260]),(false,[]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_1_3_2_1_1_2 : frontier 4 2 f2436_state_r8_0_1_3_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_1_2 : cutEval 4 f2436_state_r8_0_1_3_2_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_1_3_2_1_1_2]
  rfl
def f2436_state_r8_0_1_3_2_1_1_3 : CutState := ⟨11,[10272,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[276,8212]),(false,[1060]),(false,[324,8260]),(false,[8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_3_2_1_1_3 : frontier 4 3 f2436_state_r8_0_1_3_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_1_3 : cutEval 4 f2436_state_r8_0_1_3_2_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_3_2_1_1_3]
  rfl
def f2436_state_r8_0_1_3_2_1_1 : CutState := ⟨12,[10272,9218,8712,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[276,8212]),(false,[1060]),(false,[324,8260]),(false,[8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_3_2_1_1 : frontier 4 1 f2436_state_r8_0_1_3_2_1_1 = [f2436_state_r8_0_1_3_2_1_1_0, f2436_state_r8_0_1_3_2_1_1_1, f2436_state_r8_0_1_3_2_1_1_2, f2436_state_r8_0_1_3_2_1_1_3] := by decide +kernel
theorem f2436_done_r8_0_1_3_2_1_1 : cutEval 4 f2436_state_r8_0_1_3_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_2_1_1]
  simp [f2436_done_r8_0_1_3_2_1_1_0, f2436_done_r8_0_1_3_2_1_1_1, f2436_done_r8_0_1_3_2_1_1_2, f2436_done_r8_0_1_3_2_1_1_3]
end ShanDenseSearch
