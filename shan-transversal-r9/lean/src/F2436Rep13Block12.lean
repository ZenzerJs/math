import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_2_1_0_1_0 : CutState := ⟨12,[6146,9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036,4108]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],0,11⟩
theorem f2436_children_r13_0_2_1_0_1_0 : frontier 4 1 f2436_state_r13_0_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_1_0 : cutEval 4 f2436_state_r13_0_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_1_0_1_0]
  rfl
def f2436_state_r13_0_2_1_0_1_1 : CutState := ⟨12,[6152,9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r13_0_2_1_0_1_1 : frontier 4 5 f2436_state_r13_0_2_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_1_1 : cutEval 4 f2436_state_r13_0_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_2_1_0_1_1]
  rfl
def f2436_state_r13_0_2_1_0_1_2 : CutState := ⟨12,[9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_2_1_0_1_2 : frontier 4 1 f2436_state_r13_0_2_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_1_2 : cutEval 4 f2436_state_r13_0_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_1_0_1_2]
  rfl
def f2436_state_r13_0_2_1_0_1 : CutState := ⟨13,[9218,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_2_1_0_1 : frontier 4 1 f2436_state_r13_0_2_1_0_1 = [f2436_state_r13_0_2_1_0_1_0, f2436_state_r13_0_2_1_0_1_1, f2436_state_r13_0_2_1_0_1_2] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_1 : cutEval 4 f2436_state_r13_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_1_0_1]
  simp [f2436_done_r13_0_2_1_0_1_0, f2436_done_r13_0_2_1_0_1_1, f2436_done_r13_0_2_1_0_1_2]
def f2436_state_r13_0_2_1_0_2 : CutState := ⟨13,[9220,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,4108]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_2_1_0_2 : frontier 4 5 f2436_state_r13_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_2 : cutEval 4 f2436_state_r13_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_2_1_0_2]
  rfl
def f2436_state_r13_0_2_1_0_3 : CutState := ⟨13,[9232,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_1_0_3 : frontier 4 4 f2436_state_r13_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_3 : cutEval 4 f2436_state_r13_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_2_1_0_3]
  rfl
def f2436_state_r13_0_2_1_0_4 : CutState := ⟨13,[9248,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,4132]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r13_0_2_1_0_4 : frontier 4 3 f2436_state_r13_0_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_4 : cutEval 4 f2436_state_r13_0_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_2_1_0_4]
  rfl
def f2436_state_r13_0_2_1_0_5 : CutState := ⟨13,[4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_0_2_1_0_5 : frontier 4 1 f2436_state_r13_0_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_2_1_0_5 : cutEval 4 f2436_state_r13_0_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_1_0_5]
  rfl
end ShanDenseSearch
