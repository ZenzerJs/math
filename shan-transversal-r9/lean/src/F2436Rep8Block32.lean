import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_3_0_0_0 : CutState := ⟨12,[10248,9218,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[268,1036,4108]),(false,[148,276,1044,8212]),(false,[1060]),(false,[8260]),(false,[336,2128,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_3_0_0_0 : frontier 4 5 f2436_state_r8_0_1_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_0_0 : cutEval 4 f2436_state_r8_0_1_3_0_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_3_0_0_0]
  rfl
def f2436_state_r8_0_1_3_0_0_1 : CutState := ⟨12,[10256,9218,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[]),(false,[2082]),(false,[]),(false,[268,1036,4108,8204]),(false,[148,276,1044]),(false,[]),(false,[8260]),(false,[208,336,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_3_0_0_1 : frontier 4 1 f2436_state_r8_0_1_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_0_1 : cutEval 4 f2436_state_r8_0_1_3_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_0_0_1]
  rfl
def f2436_state_r8_0_1_3_0_0_2 : CutState := ⟨12,[10272,9218,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,4130]),(false,[]),(false,[268,1036,4108,8204]),(false,[276,8212]),(false,[1060]),(false,[8260]),(false,[336,2128,8272]),(false,[608,1120,4192])],0,11⟩
theorem f2436_children_r8_0_1_3_0_0_2 : frontier 4 5 f2436_state_r8_0_1_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_0_2 : cutEval 4 f2436_state_r8_0_1_3_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_3_0_0_2]
  rfl
def f2436_state_r8_0_1_3_0_0_3 : CutState := ⟨12,[9218,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_3_0_0_3 : frontier 4 1 f2436_state_r8_0_1_3_0_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_0_3 : cutEval 4 f2436_state_r8_0_1_3_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_0_0_3]
  rfl
def f2436_state_r8_0_1_3_0_0 : CutState := ⟨13,[9218,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[1060]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_3_0_0 : frontier 4 1 f2436_state_r8_0_1_3_0_0 = [f2436_state_r8_0_1_3_0_0_0, f2436_state_r8_0_1_3_0_0_1, f2436_state_r8_0_1_3_0_0_2, f2436_state_r8_0_1_3_0_0_3] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_0 : cutEval 4 f2436_state_r8_0_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_0_0]
  simp [f2436_done_r8_0_1_3_0_0_0, f2436_done_r8_0_1_3_0_0_1, f2436_done_r8_0_1_3_0_0_2, f2436_done_r8_0_1_3_0_0_3]
def f2436_state_r8_0_1_3_0_1 : CutState := ⟨13,[9220,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276]),(false,[164,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_3_0_1 : frontier 4 1 f2436_state_r8_0_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_1 : cutEval 4 f2436_state_r8_0_1_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_3_0_1]
  rfl
def f2436_state_r8_0_1_3_0_2 : CutState := ⟨13,[9224,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[140,268,4108]),(false,[148,276,1044,8212]),(false,[1060,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_0_2 : frontier 4 5 f2436_state_r8_0_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_2 : cutEval 4 f2436_state_r8_0_1_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_3_0_2]
  rfl
def f2436_state_r8_0_1_3_0_3 : CutState := ⟨13,[9232,8705,4624,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[164,1060]),(false,[8260]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_1_3_0_3 : frontier 4 5 f2436_state_r8_0_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_3_0_3 : cutEval 4 f2436_state_r8_0_1_3_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_3_0_3]
  rfl
end ShanDenseSearch
