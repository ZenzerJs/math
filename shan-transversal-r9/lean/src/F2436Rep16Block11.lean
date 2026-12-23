import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_1_1_0_1 : CutState := ⟨12,[8720,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_0_2_1_1_0_1 : frontier 4 1 f2436_state_r16_0_2_1_1_0_1 = [f2436_state_r16_0_2_1_1_0_1_0, f2436_state_r16_0_2_1_1_0_1_1, f2436_state_r16_0_2_1_1_0_1_2] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_1 : cutEval 4 f2436_state_r16_0_2_1_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1_0_1]
  simp [f2436_done_r16_0_2_1_1_0_1_0, f2436_done_r16_0_2_1_1_0_1_1, f2436_done_r16_0_2_1_1_0_1_2]
def f2436_state_r16_0_2_1_1_0_2_0 : CutState := ⟨11,[145,8736,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,4106]),(false,[530]),(false,[2082]),(false,[]),(false,[140,4108]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224])],0,10⟩
theorem f2436_children_r16_0_2_1_1_0_2_0 : frontier 4 3 f2436_state_r16_0_2_1_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_2_0 : cutEval 4 f2436_state_r16_0_2_1_1_0_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_1_1_0_2_0]
  rfl
def f2436_state_r16_0_2_1_1_0_2_1 : CutState := ⟨11,[1041,8736,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,2058,4106]),(false,[530]),(false,[2082]),(false,[2114]),(false,[140,4108]),(false,[8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[8272]),(false,[1120])],0,10⟩
theorem f2436_children_r16_0_2_1_1_0_2_1 : frontier 4 4 f2436_state_r16_0_2_1_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_2_1 : cutEval 4 f2436_state_r16_0_2_1_1_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_1_0_2_1]
  rfl
def f2436_state_r16_0_2_1_1_0_2_2 : CutState := ⟨11,[8209,8736,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[1044]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104]),(false,[1120])],0,10⟩
theorem f2436_children_r16_0_2_1_1_0_2_2 : frontier 4 3 f2436_state_r16_0_2_1_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_2_2 : cutEval 4 f2436_state_r16_0_2_1_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_1_1_0_2_2]
  rfl
def f2436_state_r16_0_2_1_1_0_2_3 : CutState := ⟨11,[8736,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r16_0_2_1_1_0_2_3 : frontier 4 3 f2436_state_r16_0_2_1_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_2_3 : cutEval 4 f2436_state_r16_0_2_1_1_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_1_1_0_2_3]
  rfl
def f2436_state_r16_0_2_1_1_0_2 : CutState := ⟨12,[8736,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r16_0_2_1_1_0_2 : frontier 4 1 f2436_state_r16_0_2_1_1_0_2 = [f2436_state_r16_0_2_1_1_0_2_0, f2436_state_r16_0_2_1_1_0_2_1, f2436_state_r16_0_2_1_1_0_2_2, f2436_state_r16_0_2_1_1_0_2_3] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_2 : cutEval 4 f2436_state_r16_0_2_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1_0_2]
  simp [f2436_done_r16_0_2_1_1_0_2_0, f2436_done_r16_0_2_1_1_0_2_1, f2436_done_r16_0_2_1_1_0_2_2, f2436_done_r16_0_2_1_1_0_2_3]
def f2436_state_r16_0_2_1_1_0_3 : CutState := ⟨12,[4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_1_1_0_3 : frontier 4 1 f2436_state_r16_0_2_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_3 : cutEval 4 f2436_state_r16_0_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1_0_3]
  rfl
def f2436_state_r16_0_2_1_1_0 : CutState := ⟨13,[4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_1_1_0 : frontier 4 1 f2436_state_r16_0_2_1_1_0 = [f2436_state_r16_0_2_1_1_0_0, f2436_state_r16_0_2_1_1_0_1, f2436_state_r16_0_2_1_1_0_2, f2436_state_r16_0_2_1_1_0_3] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0 : cutEval 4 f2436_state_r16_0_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1_0]
  simp [f2436_done_r16_0_2_1_1_0_0, f2436_done_r16_0_2_1_1_0_1, f2436_done_r16_0_2_1_1_0_2, f2436_done_r16_0_2_1_1_0_3]
end ShanDenseSearch
