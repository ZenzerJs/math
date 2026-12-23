import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_0_1_1_4 : CutState := ⟨13,[8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_1_1_4 : frontier 4 1 f2436_state_r7_0_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_4 : cutEval 4 f2436_state_r7_0_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_1_4]
  rfl
def f2436_state_r7_0_0_1_1 : CutState := ⟨14,[8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_1_1 : frontier 4 1 f2436_state_r7_0_0_1_1 = [f2436_state_r7_0_0_1_1_0, f2436_state_r7_0_0_1_1_1, f2436_state_r7_0_0_1_1_2, f2436_state_r7_0_0_1_1_3, f2436_state_r7_0_0_1_1_4] := by decide +kernel
theorem f2436_done_r7_0_0_1_1 : cutEval 4 f2436_state_r7_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_1]
  simp [f2436_done_r7_0_0_1_1_0, f2436_done_r7_0_0_1_1_1, f2436_done_r7_0_0_1_1_2, f2436_done_r7_0_0_1_1_3, f2436_done_r7_0_0_1_1_4]
def f2436_state_r7_0_0_1_2_0 : CutState := ⟨13,[9217,8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_2_0 : frontier 4 5 f2436_state_r7_0_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_2_0 : cutEval 4 f2436_state_r7_0_0_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_1_2_0]
  rfl
def f2436_state_r7_0_0_1_2_1 : CutState := ⟨13,[9220,8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_2_1 : frontier 4 1 f2436_state_r7_0_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_2_1 : cutEval 4 f2436_state_r7_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_2_1]
  rfl
def f2436_state_r7_0_0_1_2_2 : CutState := ⟨13,[9224,8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,4108]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_2_2 : frontier 4 5 f2436_state_r7_0_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_2_2 : cutEval 4 f2436_state_r7_0_0_1_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_1_2_2]
  rfl
def f2436_state_r7_0_0_1_2_3 : CutState := ⟨13,[9248,8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[]),(false,[196,324,8260]),(false,[208,336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_0_1_2_3 : frontier 4 1 f2436_state_r7_0_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_2_3 : cutEval 4 f2436_state_r7_0_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_2_3]
  rfl
def f2436_state_r7_0_0_1_2_4 : CutState := ⟨13,[8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_1_2_4 : frontier 4 1 f2436_state_r7_0_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_2_4 : cutEval 4 f2436_state_r7_0_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_2_4]
  rfl
def f2436_state_r7_0_0_1_2 : CutState := ⟨14,[8720,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_1_2 : frontier 4 1 f2436_state_r7_0_0_1_2 = [f2436_state_r7_0_0_1_2_0, f2436_state_r7_0_0_1_2_1, f2436_state_r7_0_0_1_2_2, f2436_state_r7_0_0_1_2_3, f2436_state_r7_0_0_1_2_4] := by decide +kernel
theorem f2436_done_r7_0_0_1_2 : cutEval 4 f2436_state_r7_0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_2]
  simp [f2436_done_r7_0_0_1_2_0, f2436_done_r7_0_0_1_2_1, f2436_done_r7_0_0_1_2_2, f2436_done_r7_0_0_1_2_3, f2436_done_r7_0_0_1_2_4]
end ShanDenseSearch
