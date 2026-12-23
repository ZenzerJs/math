import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block21
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_0_1_3 : CutState := ⟨13,[9232,8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_1_3 : frontier 4 5 f2436_state_r8_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_3 : cutEval 4 f2436_state_r8_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_0_1_3]
  rfl
def f2436_state_r8_0_1_0_1_4 : CutState := ⟨13,[9248,8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[530]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_1_0_1_4 : frontier 4 5 f2436_state_r8_0_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_4 : cutEval 4 f2436_state_r8_0_1_0_1_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_0_1_4]
  rfl
def f2436_state_r8_0_1_0_1_5 : CutState := ⟨13,[8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_0_1_0_1_5 : frontier 4 1 f2436_state_r8_0_1_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_5 : cutEval 4 f2436_state_r8_0_1_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_1_5]
  rfl
def f2436_state_r8_0_1_0_1 : CutState := ⟨14,[8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_0_1_0_1 : frontier 4 1 f2436_state_r8_0_1_0_1 = [f2436_state_r8_0_1_0_1_0, f2436_state_r8_0_1_0_1_1, f2436_state_r8_0_1_0_1_2, f2436_state_r8_0_1_0_1_3, f2436_state_r8_0_1_0_1_4, f2436_state_r8_0_1_0_1_5] := by decide +kernel
theorem f2436_done_r8_0_1_0_1 : cutEval 4 f2436_state_r8_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_1]
  simp [f2436_done_r8_0_1_0_1_0, f2436_done_r8_0_1_0_1_1, f2436_done_r8_0_1_0_1_2, f2436_done_r8_0_1_0_1_3, f2436_done_r8_0_1_0_1_4, f2436_done_r8_0_1_0_1_5]
def f2436_state_r8_0_1_0_2_0 : CutState := ⟨13,[9217,8720,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_2_0 : frontier 4 3 f2436_state_r8_0_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_2_0 : cutEval 4 f2436_state_r8_0_1_0_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_0_2_0]
  rfl
def f2436_state_r8_0_1_0_2_1 : CutState := ⟨13,[9218,8720,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_2_1 : frontier 4 4 f2436_state_r8_0_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_2_1 : cutEval 4 f2436_state_r8_0_1_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_0_2_1]
  rfl
def f2436_state_r8_0_1_0_2_2 : CutState := ⟨13,[9220,8720,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[]),(false,[196,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_2_2 : frontier 4 1 f2436_state_r8_0_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_2_2 : cutEval 4 f2436_state_r8_0_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_2_2]
  rfl
def f2436_state_r8_0_1_0_2_3 : CutState := ⟨13,[9224,8720,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_2_3 : frontier 4 5 f2436_state_r8_0_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_2_3 : cutEval 4 f2436_state_r8_0_1_0_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_0_2_3]
  rfl
end ShanDenseSearch
