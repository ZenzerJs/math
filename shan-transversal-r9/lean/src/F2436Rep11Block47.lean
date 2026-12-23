import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4_3_0_0_4 : CutState := ⟨12,[8706,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_3_0_0_4 : frontier 4 1 f2436_state_r11_0_4_3_0_0_4 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_0_4 : cutEval 4 f2436_state_r11_0_4_3_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_0_4]
  rfl
def f2436_state_r11_0_4_3_0_0 : CutState := ⟨13,[8706,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_3_0_0 : frontier 4 1 f2436_state_r11_0_4_3_0_0 = [f2436_state_r11_0_4_3_0_0_0, f2436_state_r11_0_4_3_0_0_1, f2436_state_r11_0_4_3_0_0_2, f2436_state_r11_0_4_3_0_0_3, f2436_state_r11_0_4_3_0_0_4] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_0 : cutEval 4 f2436_state_r11_0_4_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_0]
  simp [f2436_done_r11_0_4_3_0_0_0, f2436_done_r11_0_4_3_0_0_1, f2436_done_r11_0_4_3_0_0_2, f2436_done_r11_0_4_3_0_0_3, f2436_done_r11_0_4_3_0_0_4]
def f2436_state_r11_0_4_3_0_1_0 : CutState := ⟨12,[9217,8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r11_0_4_3_0_1_0 : frontier 4 2 f2436_state_r11_0_4_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1_0 : cutEval 4 f2436_state_r11_0_4_3_0_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_4_3_0_1_0]
  rfl
def f2436_state_r11_0_4_3_0_1_1 : CutState := ⟨12,[9218,8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r11_0_4_3_0_1_1 : frontier 4 1 f2436_state_r11_0_4_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1_1 : cutEval 4 f2436_state_r11_0_4_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_1_1]
  rfl
def f2436_state_r11_0_4_3_0_1_2 : CutState := ⟨12,[9224,8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_1_2 : frontier 4 5 f2436_state_r11_0_4_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1_2 : cutEval 4 f2436_state_r11_0_4_3_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_4_3_0_1_2]
  rfl
def f2436_state_r11_0_4_3_0_1_3 : CutState := ⟨12,[9232,8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[196,2116,4164]),(false,[208,336]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_1_3 : frontier 4 1 f2436_state_r11_0_4_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1_3 : cutEval 4 f2436_state_r11_0_4_3_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_1_3]
  rfl
def f2436_state_r11_0_4_3_0_1_4 : CutState := ⟨12,[8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_3_0_1_4 : frontier 4 1 f2436_state_r11_0_4_3_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1_4 : cutEval 4 f2436_state_r11_0_4_3_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_1_4]
  rfl
def f2436_state_r11_0_4_3_0_1 : CutState := ⟨13,[8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_3_0_1 : frontier 4 1 f2436_state_r11_0_4_3_0_1 = [f2436_state_r11_0_4_3_0_1_0, f2436_state_r11_0_4_3_0_1_1, f2436_state_r11_0_4_3_0_1_2, f2436_state_r11_0_4_3_0_1_3, f2436_state_r11_0_4_3_0_1_4] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_1 : cutEval 4 f2436_state_r11_0_4_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_1]
  simp [f2436_done_r11_0_4_3_0_1_0, f2436_done_r11_0_4_3_0_1_1, f2436_done_r11_0_4_3_0_1_2, f2436_done_r11_0_4_3_0_1_3, f2436_done_r11_0_4_3_0_1_4]
end ShanDenseSearch
