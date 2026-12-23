import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block43
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4_1_1 : CutState := ⟨14,[4640,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r11_0_4_1_1 : frontier 4 2 f2436_state_r11_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_1 : cutEval 4 f2436_state_r11_0_4_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_4_1_1]
  rfl
def f2436_state_r11_0_4_1_2 : CutState := ⟨14,[2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r11_0_4_1_2 : frontier 4 1 f2436_state_r11_0_4_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_1_2 : cutEval 4 f2436_state_r11_0_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1_2]
  rfl
def f2436_state_r11_0_4_1 : CutState := ⟨15,[2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r11_0_4_1 : frontier 4 1 f2436_state_r11_0_4_1 = [f2436_state_r11_0_4_1_0, f2436_state_r11_0_4_1_1, f2436_state_r11_0_4_1_2] := by decide +kernel
theorem f2436_done_r11_0_4_1 : cutEval 4 f2436_state_r11_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_1]
  simp [f2436_done_r11_0_4_1_0, f2436_done_r11_0_4_1_1, f2436_done_r11_0_4_1_2]
def f2436_state_r11_0_4_2_0_0 : CutState := ⟨13,[8706,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[548,1060]),(false,[]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_2_0_0 : frontier 4 3 f2436_state_r11_0_4_2_0_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_0 : cutEval 4 f2436_state_r11_0_4_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_4_2_0_0]
  rfl
def f2436_state_r11_0_4_2_0_1 : CutState := ⟨13,[8708,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_0_4_2_0_1 : frontier 4 3 f2436_state_r11_0_4_2_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_1 : cutEval 4 f2436_state_r11_0_4_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_4_2_0_1]
  rfl
def f2436_state_r11_0_4_2_0_2_0 : CutState := ⟨12,[9217,8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196]),(false,[2128]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_2_0_2_0 : frontier 4 5 f2436_state_r11_0_4_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2_0 : cutEval 4 f2436_state_r11_0_4_2_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_4_2_0_2_0]
  rfl
def f2436_state_r11_0_4_2_0_2_1 : CutState := ⟨12,[9218,8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,4106]),(false,[146,274,2066]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548,1060]),(false,[]),(false,[2128]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_2_0_2_1 : frontier 4 4 f2436_state_r11_0_4_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2_1 : cutEval 4 f2436_state_r11_0_4_2_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_2_0_2_1]
  rfl
def f2436_state_r11_0_4_2_0_2_2 : CutState := ⟨12,[9220,8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546,1058]),(false,[]),(false,[140,268,4108]),(false,[148,276,2068]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_2_0_2_2 : frontier 4 4 f2436_state_r11_0_4_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2_2 : cutEval 4 f2436_state_r11_0_4_2_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_2_0_2_2]
  rfl
end ShanDenseSearch
