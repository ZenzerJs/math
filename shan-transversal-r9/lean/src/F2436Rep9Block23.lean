import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_1_2_1_2 : CutState := ⟨12,[9218,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,1044,8212]),(false,[292,1060,8228]),(false,[324,8260]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_1_2_1_2 : frontier 4 1 f2436_state_r9_0_2_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_1_2 : cutEval 4 f2436_state_r9_0_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_1_2_1_2]
  rfl
def f2436_state_r9_0_2_1_2_1 : CutState := ⟨13,[9218,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,1044,8212]),(false,[292,1060,8228]),(false,[324,8260]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_1_2_1 : frontier 4 1 f2436_state_r9_0_2_1_2_1 = [f2436_state_r9_0_2_1_2_1_0, f2436_state_r9_0_2_1_2_1_1, f2436_state_r9_0_2_1_2_1_2] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_1 : cutEval 4 f2436_state_r9_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_1_2_1]
  simp [f2436_done_r9_0_2_1_2_1_0, f2436_done_r9_0_2_1_2_1_1, f2436_done_r9_0_2_1_2_1_2]
def f2436_state_r9_0_2_1_2_2 : CutState := ⟨13,[9220,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_1_2_2 : frontier 4 3 f2436_state_r9_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_2 : cutEval 4 f2436_state_r9_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_1_2_2]
  rfl
def f2436_state_r9_0_2_1_2_3 : CutState := ⟨13,[9232,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,4116]),(false,[292,1060,8228]),(false,[324,4164,8260]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_1_2_3 : frontier 4 4 f2436_state_r9_0_2_1_2_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_3 : cutEval 4 f2436_state_r9_0_2_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_1_2_3]
  rfl
def f2436_state_r9_0_2_1_2_4 : CutState := ⟨13,[9248,4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,1044,8212]),(false,[164,292,4132]),(false,[324,4164,8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r9_0_2_1_2_4 : frontier 4 4 f2436_state_r9_0_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_4 : cutEval 4 f2436_state_r9_0_2_1_2_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_1_2_4]
  rfl
def f2436_state_r9_0_2_1_2_5 : CutState := ⟨13,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_1_2_5 : frontier 4 1 f2436_state_r9_0_2_1_2_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_2_5 : cutEval 4 f2436_state_r9_0_2_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_1_2_5]
  rfl
def f2436_state_r9_0_2_1_2 : CutState := ⟨14,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_1_2 : frontier 4 1 f2436_state_r9_0_2_1_2 = [f2436_state_r9_0_2_1_2_0, f2436_state_r9_0_2_1_2_1, f2436_state_r9_0_2_1_2_2, f2436_state_r9_0_2_1_2_3, f2436_state_r9_0_2_1_2_4, f2436_state_r9_0_2_1_2_5] := by decide +kernel
theorem f2436_done_r9_0_2_1_2 : cutEval 4 f2436_state_r9_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_1_2]
  simp [f2436_done_r9_0_2_1_2_0, f2436_done_r9_0_2_1_2_1, f2436_done_r9_0_2_1_2_2, f2436_done_r9_0_2_1_2_3, f2436_done_r9_0_2_1_2_4, f2436_done_r9_0_2_1_2_5]
def f2436_state_r9_0_2_1_3 : CutState := ⟨14,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r9_0_2_1_3 : frontier 4 1 f2436_state_r9_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_3 : cutEval 4 f2436_state_r9_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_1_3]
  rfl
end ShanDenseSearch
