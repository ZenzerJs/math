import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_2_1_0 : CutState := ⟨14,[8705,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r5_0_2_1_0 : frontier 4 1 f2436_state_r5_0_2_1_0 = [f2436_state_r5_0_2_1_0_0, f2436_state_r5_0_2_1_0_1, f2436_state_r5_0_2_1_0_2, f2436_state_r5_0_2_1_0_3, f2436_state_r5_0_2_1_0_4] := by decide +kernel
theorem f2436_done_r5_0_2_1_0 : cutEval 4 f2436_state_r5_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_1_0]
  simp [f2436_done_r5_0_2_1_0_0, f2436_done_r5_0_2_1_0_1, f2436_done_r5_0_2_1_0_2, f2436_done_r5_0_2_1_0_3, f2436_done_r5_0_2_1_0_4]
def f2436_state_r5_0_2_1_1 : CutState := ⟨14,[8706,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r5_0_2_1_1 : frontier 4 5 f2436_state_r5_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_1 : cutEval 4 f2436_state_r5_0_2_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_1_1]
  rfl
def f2436_state_r5_0_2_1_2 : CutState := ⟨14,[8720,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r5_0_2_1_2 : frontier 4 5 f2436_state_r5_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_2 : cutEval 4 f2436_state_r5_0_2_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_1_2]
  rfl
def f2436_state_r5_0_2_1_3_0 : CutState := ⟨13,[9217,8736,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,1036,4108]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r5_0_2_1_3_0 : frontier 4 4 f2436_state_r5_0_2_1_3_0 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_3_0 : cutEval 4 f2436_state_r5_0_2_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_2_1_3_0]
  rfl
def f2436_state_r5_0_2_1_3_1 : CutState := ⟨13,[9218,8736,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[1044,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r5_0_2_1_3_1 : frontier 4 4 f2436_state_r5_0_2_1_3_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_3_1 : cutEval 4 f2436_state_r5_0_2_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_2_1_3_1]
  rfl
def f2436_state_r5_0_2_1_3_2 : CutState := ⟨13,[9220,8736,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r5_0_2_1_3_2 : frontier 4 1 f2436_state_r5_0_2_1_3_2 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_3_2 : cutEval 4 f2436_state_r5_0_2_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_1_3_2]
  rfl
def f2436_state_r5_0_2_1_3_3 : CutState := ⟨13,[9232,8736,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[]),(false,[164,292,1060]),(false,[196,324,4164,8260]),(false,[]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r5_0_2_1_3_3 : frontier 4 1 f2436_state_r5_0_2_1_3_3 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_3_3 : cutEval 4 f2436_state_r5_0_2_1_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_1_3_3]
  rfl
def f2436_state_r5_0_2_1_3_4 : CutState := ⟨13,[8736,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r5_0_2_1_3_4 : frontier 4 1 f2436_state_r5_0_2_1_3_4 = [] := by decide +kernel
theorem f2436_done_r5_0_2_1_3_4 : cutEval 4 f2436_state_r5_0_2_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_1_3_4]
  rfl
end ShanDenseSearch
