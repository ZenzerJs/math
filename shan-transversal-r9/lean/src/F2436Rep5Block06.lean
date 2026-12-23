import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_0_3_0 : CutState := ⟨14,[8705,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[2084]),(false,[8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_3_0 : frontier 4 6 f2436_state_r5_0_0_3_0 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_0 : cutEval 4 f2436_state_r5_0_0_3_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_0_0_3_0]
  rfl
def f2436_state_r5_0_0_3_1_0 : CutState := ⟨13,[9217,8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_0_3_1_0 : frontier 4 5 f2436_state_r5_0_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_1_0 : cutEval 4 f2436_state_r5_0_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_0_3_1_0]
  rfl
def f2436_state_r5_0_0_3_1_1 : CutState := ⟨13,[9224,8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_0_3_1_1 : frontier 4 2 f2436_state_r5_0_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_1_1 : cutEval 4 f2436_state_r5_0_0_3_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_0_0_3_1_1]
  rfl
def f2436_state_r5_0_0_3_1_2 : CutState := ⟨13,[9232,8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[196,324,2116]),(false,[208,336,4176]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_0_3_1_2 : frontier 4 1 f2436_state_r5_0_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_1_2 : cutEval 4 f2436_state_r5_0_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_3_1_2]
  rfl
def f2436_state_r5_0_0_3_1_3 : CutState := ⟨13,[9248,8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_0_3_1_3 : frontier 4 5 f2436_state_r5_0_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_1_3 : cutEval 4 f2436_state_r5_0_0_3_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_0_3_1_3]
  rfl
def f2436_state_r5_0_0_3_1_4 : CutState := ⟨13,[8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_3_1_4 : frontier 4 1 f2436_state_r5_0_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_1_4 : cutEval 4 f2436_state_r5_0_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_3_1_4]
  rfl
def f2436_state_r5_0_0_3_1 : CutState := ⟨14,[8708,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_3_1 : frontier 4 1 f2436_state_r5_0_0_3_1 = [f2436_state_r5_0_0_3_1_0, f2436_state_r5_0_0_3_1_1, f2436_state_r5_0_0_3_1_2, f2436_state_r5_0_0_3_1_3, f2436_state_r5_0_0_3_1_4] := by decide +kernel
theorem f2436_done_r5_0_0_3_1 : cutEval 4 f2436_state_r5_0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_3_1]
  simp [f2436_done_r5_0_0_3_1_0, f2436_done_r5_0_0_3_1_1, f2436_done_r5_0_0_3_1_2, f2436_done_r5_0_0_3_1_3, f2436_done_r5_0_0_3_1_4]
def f2436_state_r5_0_0_3_2 : CutState := ⟨14,[8712,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r5_0_0_3_2 : frontier 4 3 f2436_state_r5_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r5_0_0_3_2 : cutEval 4 f2436_state_r5_0_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_3_2]
  rfl
end ShanDenseSearch
