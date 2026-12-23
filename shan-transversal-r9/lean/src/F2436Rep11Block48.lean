import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4_3_0_2_0 : CutState := ⟨12,[9217,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_2_0 : frontier 4 4 f2436_state_r11_0_4_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_0 : cutEval 4 f2436_state_r11_0_4_3_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_3_0_2_0]
  rfl
def f2436_state_r11_0_4_3_0_2_1_0 : CutState := ⟨11,[145,9218,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266,2058,4106]),(false,[274]),(false,[546]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[276,1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r11_0_4_3_0_2_1_0 : frontier 4 4 f2436_state_r11_0_4_3_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_1_0 : cutEval 4 f2436_state_r11_0_4_3_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_3_0_2_1_0]
  rfl
def f2436_state_r11_0_4_3_0_2_1_1 : CutState := ⟨11,[1041,9218,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[548]),(false,[]),(false,[8272]),(false,[608])],0,10⟩
theorem f2436_children_r11_0_4_3_0_2_1_1 : frontier 4 4 f2436_state_r11_0_4_3_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_1_1 : cutEval 4 f2436_state_r11_0_4_3_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_3_0_2_1_1]
  rfl
def f2436_state_r11_0_4_3_0_2_1_2 : CutState := ⟨11,[8209,9218,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[548]),(false,[]),(false,[1104]),(false,[608])],0,10⟩
theorem f2436_children_r11_0_4_3_0_2_1_2 : frontier 4 3 f2436_state_r11_0_4_3_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_1_2 : cutEval 4 f2436_state_r11_0_4_3_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_4_3_0_2_1_2]
  rfl
def f2436_state_r11_0_4_3_0_2_1_3 : CutState := ⟨11,[9218,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_2_1_3 : frontier 4 1 f2436_state_r11_0_4_3_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_1_3 : cutEval 4 f2436_state_r11_0_4_3_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_2_1_3]
  rfl
def f2436_state_r11_0_4_3_0_2_1 : CutState := ⟨12,[9218,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_2_1 : frontier 4 1 f2436_state_r11_0_4_3_0_2_1 = [f2436_state_r11_0_4_3_0_2_1_0, f2436_state_r11_0_4_3_0_2_1_1, f2436_state_r11_0_4_3_0_2_1_2, f2436_state_r11_0_4_3_0_2_1_3] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_1 : cutEval 4 f2436_state_r11_0_4_3_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_3_0_2_1]
  simp [f2436_done_r11_0_4_3_0_2_1_0, f2436_done_r11_0_4_3_0_2_1_1, f2436_done_r11_0_4_3_0_2_1_2, f2436_done_r11_0_4_3_0_2_1_3]
def f2436_state_r11_0_4_3_0_2_2 : CutState := ⟨12,[9220,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[548,2084]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_2_2 : frontier 4 4 f2436_state_r11_0_4_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_2 : cutEval 4 f2436_state_r11_0_4_3_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_3_0_2_2]
  rfl
def f2436_state_r11_0_4_3_0_2_3 : CutState := ⟨12,[9232,8712,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[548]),(false,[196,2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_3_0_2_3 : frontier 4 4 f2436_state_r11_0_4_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_3_0_2_3 : cutEval 4 f2436_state_r11_0_4_3_0_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_3_0_2_3]
  rfl
end ShanDenseSearch
