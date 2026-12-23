import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_2_1_2_2 : CutState := ⟨12,[9224,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_1_2_2 : frontier 4 1 f2436_state_r8_0_1_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_2_2 : cutEval 4 f2436_state_r8_0_1_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_2_2]
  rfl
def f2436_state_r8_0_1_2_1_2 : CutState := ⟨13,[9224,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_1_2 : frontier 4 1 f2436_state_r8_0_1_2_1_2 = [f2436_state_r8_0_1_2_1_2_0, f2436_state_r8_0_1_2_1_2_1, f2436_state_r8_0_1_2_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_2 : cutEval 4 f2436_state_r8_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_2]
  simp [f2436_done_r8_0_1_2_1_2_0, f2436_done_r8_0_1_2_1_2_1, f2436_done_r8_0_1_2_1_2_2]
def f2436_state_r8_0_1_2_1_3 : CutState := ⟨13,[9232,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066,4114]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_1_3 : frontier 4 1 f2436_state_r8_0_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_3 : cutEval 4 f2436_state_r8_0_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_3]
  rfl
def f2436_state_r8_0_1_2_1_4 : CutState := ⟨13,[9248,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[]),(false,[8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_1_4 : frontier 4 1 f2436_state_r8_0_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_4 : cutEval 4 f2436_state_r8_0_1_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_4]
  rfl
def f2436_state_r8_0_1_2_1_5 : CutState := ⟨13,[8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_1_5 : frontier 4 1 f2436_state_r8_0_1_2_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_5 : cutEval 4 f2436_state_r8_0_1_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_5]
  rfl
def f2436_state_r8_0_1_2_1 : CutState := ⟨14,[8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_1 : frontier 4 1 f2436_state_r8_0_1_2_1 = [f2436_state_r8_0_1_2_1_0, f2436_state_r8_0_1_2_1_1, f2436_state_r8_0_1_2_1_2, f2436_state_r8_0_1_2_1_3, f2436_state_r8_0_1_2_1_4, f2436_state_r8_0_1_2_1_5] := by decide +kernel
theorem f2436_done_r8_0_1_2_1 : cutEval 4 f2436_state_r8_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1]
  simp [f2436_done_r8_0_1_2_1_0, f2436_done_r8_0_1_2_1_1, f2436_done_r8_0_1_2_1_2, f2436_done_r8_0_1_2_1_3, f2436_done_r8_0_1_2_1_4, f2436_done_r8_0_1_2_1_5]
def f2436_state_r8_0_1_2_2_0 : CutState := ⟨13,[9217,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_2_0 : frontier 4 5 f2436_state_r8_0_1_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_0 : cutEval 4 f2436_state_r8_0_1_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_2_0]
  rfl
def f2436_state_r8_0_1_2_2_1_0 : CutState := ⟨12,[10248,9218,8720,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036]),(false,[276,1044]),(false,[1060,8228]),(false,[324,8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r8_0_1_2_2_1_0 : frontier 4 5 f2436_state_r8_0_1_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_2_1_0 : cutEval 4 f2436_state_r8_0_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_2_1_0]
  rfl
end ShanDenseSearch
