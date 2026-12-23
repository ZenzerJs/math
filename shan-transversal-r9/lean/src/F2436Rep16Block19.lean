import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block18
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_3_1_1 : CutState := ⟨13,[4610,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],1,11⟩
theorem f2436_children_r16_0_2_3_1_1 : frontier 4 2 f2436_state_r16_0_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_1 : cutEval 4 f2436_state_r16_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_0_2_3_1_1]
  rfl
def f2436_state_r16_0_2_3_1_2_0 : CutState := ⟨12,[8705,4616,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,4114]),(false,[2082,4130]),(false,[]),(false,[140,1036]),(false,[148,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[8260]),(false,[1104]),(false,[224])],0,11⟩
theorem f2436_children_r16_0_2_3_1_2_0 : frontier 4 3 f2436_state_r16_0_2_3_1_2_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_2_0 : cutEval 4 f2436_state_r16_0_2_3_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_3_1_2_0]
  rfl
def f2436_state_r16_0_2_3_1_2_1 : CutState := ⟨12,[8706,4616,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[224])],0,11⟩
theorem f2436_children_r16_0_2_3_1_2_1 : frontier 4 5 f2436_state_r16_0_2_3_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_2_1 : cutEval 4 f2436_state_r16_0_2_3_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_3_1_2_1]
  rfl
def f2436_state_r16_0_2_3_1_2_2 : CutState := ⟨12,[8720,4616,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[4114]),(false,[]),(false,[2114,4162]),(false,[140,1036]),(false,[148,1044,4116]),(false,[8228]),(false,[196,324,4164,8260]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r16_0_2_3_1_2_2 : frontier 4 1 f2436_state_r16_0_2_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_2_2 : cutEval 4 f2436_state_r16_0_2_3_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_3_1_2_2]
  rfl
def f2436_state_r16_0_2_3_1_2_3 : CutState := ⟨12,[4616,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[530,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r16_0_2_3_1_2_3 : frontier 4 1 f2436_state_r16_0_2_3_1_2_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_2_3 : cutEval 4 f2436_state_r16_0_2_3_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_3_1_2_3]
  rfl
def f2436_state_r16_0_2_3_1_2 : CutState := ⟨13,[4616,2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[530,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r16_0_2_3_1_2 : frontier 4 1 f2436_state_r16_0_2_3_1_2 = [f2436_state_r16_0_2_3_1_2_0, f2436_state_r16_0_2_3_1_2_1, f2436_state_r16_0_2_3_1_2_2, f2436_state_r16_0_2_3_1_2_3] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_2 : cutEval 4 f2436_state_r16_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_3_1_2]
  simp [f2436_done_r16_0_2_3_1_2_0, f2436_done_r16_0_2_3_1_2_1, f2436_done_r16_0_2_3_1_2_2, f2436_done_r16_0_2_3_1_2_3]
def f2436_state_r16_0_2_3_1_3 : CutState := ⟨13,[2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],2,11⟩
theorem f2436_children_r16_0_2_3_1_3 : frontier 4 1 f2436_state_r16_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_3_1_3 : cutEval 4 f2436_state_r16_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_3_1_3]
  rfl
def f2436_state_r16_0_2_3_1 : CutState := ⟨14,[2564,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,1044,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],2,11⟩
theorem f2436_children_r16_0_2_3_1 : frontier 4 1 f2436_state_r16_0_2_3_1 = [f2436_state_r16_0_2_3_1_0, f2436_state_r16_0_2_3_1_1, f2436_state_r16_0_2_3_1_2, f2436_state_r16_0_2_3_1_3] := by decide +kernel
theorem f2436_done_r16_0_2_3_1 : cutEval 4 f2436_state_r16_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_3_1]
  simp [f2436_done_r16_0_2_3_1_0, f2436_done_r16_0_2_3_1_1, f2436_done_r16_0_2_3_1_2, f2436_done_r16_0_2_3_1_3]
end ShanDenseSearch
