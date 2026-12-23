import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4_1_0_2_0 : CutState := ⟨12,[9217,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[196]),(false,[208,336,1104,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_4_1_0_2_0 : frontier 4 2 f2436_state_r11_0_4_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2_0 : cutEval 4 f2436_state_r11_0_4_1_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_4_1_0_2_0]
  rfl
def f2436_state_r11_0_4_1_0_2_1 : CutState := ⟨12,[9218,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_4_1_0_2_1 : frontier 4 3 f2436_state_r11_0_4_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2_1 : cutEval 4 f2436_state_r11_0_4_1_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_4_1_0_2_1]
  rfl
def f2436_state_r11_0_4_1_0_2_2 : CutState := ⟨12,[9220,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276]),(false,[]),(false,[196,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_4_1_0_2_2 : frontier 4 1 f2436_state_r11_0_4_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2_2 : cutEval 4 f2436_state_r11_0_4_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_0_2_2]
  rfl
def f2436_state_r11_0_4_1_0_2_3 : CutState := ⟨12,[9224,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,4108]),(false,[148,276,1044]),(false,[1060]),(false,[196,4164]),(false,[208,336,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_4_1_0_2_3 : frontier 4 5 f2436_state_r11_0_4_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2_3 : cutEval 4 f2436_state_r11_0_4_1_0_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_4_1_0_2_3]
  rfl
def f2436_state_r11_0_4_1_0_2_4 : CutState := ⟨12,[8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[196,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r11_0_4_1_0_2_4 : frontier 4 1 f2436_state_r11_0_4_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2_4 : cutEval 4 f2436_state_r11_0_4_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_0_2_4]
  rfl
def f2436_state_r11_0_4_1_0_2 : CutState := ⟨13,[8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[196,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r11_0_4_1_0_2 : frontier 4 1 f2436_state_r11_0_4_1_0_2 = [f2436_state_r11_0_4_1_0_2_0, f2436_state_r11_0_4_1_0_2_1, f2436_state_r11_0_4_1_0_2_2, f2436_state_r11_0_4_1_0_2_3, f2436_state_r11_0_4_1_0_2_4] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_2 : cutEval 4 f2436_state_r11_0_4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_0_2]
  simp [f2436_done_r11_0_4_1_0_2_0, f2436_done_r11_0_4_1_0_2_1, f2436_done_r11_0_4_1_0_2_2, f2436_done_r11_0_4_1_0_2_3, f2436_done_r11_0_4_1_0_2_4]
def f2436_state_r11_0_4_1_0_3 : CutState := ⟨13,[4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_0_4_1_0_3 : frontier 4 1 f2436_state_r11_0_4_1_0_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_0_3 : cutEval 4 f2436_state_r11_0_4_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_0_3]
  rfl
def f2436_state_r11_0_4_1_0 : CutState := ⟨14,[4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_0_4_1_0 : frontier 4 1 f2436_state_r11_0_4_1_0 = [f2436_state_r11_0_4_1_0_0, f2436_state_r11_0_4_1_0_1, f2436_state_r11_0_4_1_0_2, f2436_state_r11_0_4_1_0_3] := by decide +kernel
theorem f2436_done_r11_0_4_1_0 : cutEval 4 f2436_state_r11_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_0]
  simp [f2436_done_r11_0_4_1_0_0, f2436_done_r11_0_4_1_0_1, f2436_done_r11_0_4_1_0_2, f2436_done_r11_0_4_1_0_3]
end ShanDenseSearch
