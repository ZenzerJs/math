import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_3_1_0_0 : CutState := ⟨13,[8706,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r11_0_3_1_0_0 : frontier 4 5 f2436_state_r11_0_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_0 : cutEval 4 f2436_state_r11_0_3_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_3_1_0_0]
  rfl
def f2436_state_r11_0_3_1_0_1 : CutState := ⟨13,[8712,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_0_3_1_0_1 : frontier 4 5 f2436_state_r11_0_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_1 : cutEval 4 f2436_state_r11_0_3_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_3_1_0_1]
  rfl
def f2436_state_r11_0_3_1_0_2_0 : CutState := ⟨12,[9217,8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196]),(false,[592,1104]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r11_0_3_1_0_2_0 : frontier 4 2 f2436_state_r11_0_3_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2_0 : cutEval 4 f2436_state_r11_0_3_1_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_3_1_0_2_0]
  rfl
def f2436_state_r11_0_3_1_0_2_1 : CutState := ⟨12,[9218,8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[]),(false,[592,1104]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r11_0_3_1_0_2_1 : frontier 4 3 f2436_state_r11_0_3_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2_1 : cutEval 4 f2436_state_r11_0_3_1_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_3_1_0_2_1]
  rfl
def f2436_state_r11_0_3_1_0_2_2 : CutState := ⟨12,[9220,8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,4108]),(false,[]),(false,[164,292]),(false,[196,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r11_0_3_1_0_2_2 : frontier 4 1 f2436_state_r11_0_3_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2_2 : cutEval 4 f2436_state_r11_0_3_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_3_1_0_2_2]
  rfl
def f2436_state_r11_0_3_1_0_2_3 : CutState := ⟨12,[9224,8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,1104]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r11_0_3_1_0_2_3 : frontier 4 5 f2436_state_r11_0_3_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2_3 : cutEval 4 f2436_state_r11_0_3_1_0_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_3_1_0_2_3]
  rfl
def f2436_state_r11_0_3_1_0_2_4 : CutState := ⟨12,[8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r11_0_3_1_0_2_4 : frontier 4 1 f2436_state_r11_0_3_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2_4 : cutEval 4 f2436_state_r11_0_3_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_3_1_0_2_4]
  rfl
def f2436_state_r11_0_3_1_0_2 : CutState := ⟨13,[8736,4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r11_0_3_1_0_2 : frontier 4 1 f2436_state_r11_0_3_1_0_2 = [f2436_state_r11_0_3_1_0_2_0, f2436_state_r11_0_3_1_0_2_1, f2436_state_r11_0_3_1_0_2_2, f2436_state_r11_0_3_1_0_2_3, f2436_state_r11_0_3_1_0_2_4] := by decide +kernel
theorem f2436_done_r11_0_3_1_0_2 : cutEval 4 f2436_state_r11_0_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_3_1_0_2]
  simp [f2436_done_r11_0_3_1_0_2_0, f2436_done_r11_0_3_1_0_2_1, f2436_done_r11_0_3_1_0_2_2, f2436_done_r11_0_3_1_0_2_3, f2436_done_r11_0_3_1_0_2_4]
end ShanDenseSearch
