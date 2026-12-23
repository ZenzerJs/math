import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block27
import F2436Rep8Block28
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_2_2_3_0 : CutState := ⟨12,[10242,9224,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[4114]),(false,[546]),(false,[4162]),(false,[140,268]),(false,[276]),(false,[8228]),(false,[324,8260]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_2_2_3_0 : frontier 4 5 f2436_state_r8_0_1_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_3_0 : cutEval 4 f2436_state_r8_0_1_2_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_2_3_0]
  rfl
def f2436_state_r8_0_1_2_2_3_1 : CutState := ⟨12,[10272,9224,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,2058]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268]),(false,[276]),(false,[1060]),(false,[196,324,4164,8260]),(false,[]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_1_2_2_3_1 : frontier 4 3 f2436_state_r8_0_1_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_3_1 : cutEval 4 f2436_state_r8_0_1_2_2_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_2_2_3_1]
  rfl
def f2436_state_r8_0_1_2_2_3_2 : CutState := ⟨12,[9224,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_2_3_2 : frontier 4 1 f2436_state_r8_0_1_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_3_2 : cutEval 4 f2436_state_r8_0_1_2_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_2_3_2]
  rfl
def f2436_state_r8_0_1_2_2_3 : CutState := ⟨13,[9224,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_2_3 : frontier 4 1 f2436_state_r8_0_1_2_2_3 = [f2436_state_r8_0_1_2_2_3_0, f2436_state_r8_0_1_2_2_3_1, f2436_state_r8_0_1_2_2_3_2] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_3 : cutEval 4 f2436_state_r8_0_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_2_3]
  simp [f2436_done_r8_0_1_2_2_3_0, f2436_done_r8_0_1_2_2_3_1, f2436_done_r8_0_1_2_2_3_2]
def f2436_state_r8_0_1_2_2_4 : CutState := ⟨13,[9248,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276,1044]),(false,[]),(false,[324,4164,8260]),(false,[1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_1_2_2_4 : frontier 4 1 f2436_state_r8_0_1_2_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_4 : cutEval 4 f2436_state_r8_0_1_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_2_4]
  rfl
def f2436_state_r8_0_1_2_2_5 : CutState := ⟨13,[8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r8_0_1_2_2_5 : frontier 4 1 f2436_state_r8_0_1_2_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_5 : cutEval 4 f2436_state_r8_0_1_2_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_2_5]
  rfl
def f2436_state_r8_0_1_2_2 : CutState := ⟨14,[8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r8_0_1_2_2 : frontier 4 1 f2436_state_r8_0_1_2_2 = [f2436_state_r8_0_1_2_2_0, f2436_state_r8_0_1_2_2_1, f2436_state_r8_0_1_2_2_2, f2436_state_r8_0_1_2_2_3, f2436_state_r8_0_1_2_2_4, f2436_state_r8_0_1_2_2_5] := by decide +kernel
theorem f2436_done_r8_0_1_2_2 : cutEval 4 f2436_state_r8_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_2]
  simp [f2436_done_r8_0_1_2_2_0, f2436_done_r8_0_1_2_2_1, f2436_done_r8_0_1_2_2_2, f2436_done_r8_0_1_2_2_3, f2436_done_r8_0_1_2_2_4, f2436_done_r8_0_1_2_2_5]
def f2436_state_r8_0_1_2_3_0 : CutState := ⟨13,[9217,8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_3_0 : frontier 4 5 f2436_state_r8_0_1_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_0 : cutEval 4 f2436_state_r8_0_1_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_3_0]
  rfl
end ShanDenseSearch
