import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block25
import F2436Rep8Block27
import F2436Rep8Block29
import F2436Rep8Block30
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_2_3_1 : CutState := ⟨13,[9218,8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[292,1060]),(false,[324,8260]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_3_1 : frontier 4 1 f2436_state_r8_0_1_2_3_1 = [f2436_state_r8_0_1_2_3_1_0, f2436_state_r8_0_1_2_3_1_1, f2436_state_r8_0_1_2_3_1_2] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_1 : cutEval 4 f2436_state_r8_0_1_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_3_1]
  simp [f2436_done_r8_0_1_2_3_1_0, f2436_done_r8_0_1_2_3_1_1, f2436_done_r8_0_1_2_3_1_2]
def f2436_state_r8_0_1_2_3_2 : CutState := ⟨13,[9220,8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268]),(false,[]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_3_2 : frontier 4 1 f2436_state_r8_0_1_2_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_2 : cutEval 4 f2436_state_r8_0_1_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_3_2]
  rfl
def f2436_state_r8_0_1_2_3_3 : CutState := ⟨13,[9224,8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_3_3 : frontier 4 6 f2436_state_r8_0_1_2_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_3 : cutEval 4 f2436_state_r8_0_1_2_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_1_2_3_3]
  rfl
def f2436_state_r8_0_1_2_3_4 : CutState := ⟨13,[9232,8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[]),(false,[292,1060]),(false,[324,4164,8260]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r8_0_1_2_3_4 : frontier 4 1 f2436_state_r8_0_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_4 : cutEval 4 f2436_state_r8_0_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_3_4]
  rfl
def f2436_state_r8_0_1_2_3_5 : CutState := ⟨13,[8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_3_5 : frontier 4 1 f2436_state_r8_0_1_2_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_3_5 : cutEval 4 f2436_state_r8_0_1_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_3_5]
  rfl
def f2436_state_r8_0_1_2_3 : CutState := ⟨14,[8736,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_3 : frontier 4 1 f2436_state_r8_0_1_2_3 = [f2436_state_r8_0_1_2_3_0, f2436_state_r8_0_1_2_3_1, f2436_state_r8_0_1_2_3_2, f2436_state_r8_0_1_2_3_3, f2436_state_r8_0_1_2_3_4, f2436_state_r8_0_1_2_3_5] := by decide +kernel
theorem f2436_done_r8_0_1_2_3 : cutEval 4 f2436_state_r8_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_3]
  simp [f2436_done_r8_0_1_2_3_0, f2436_done_r8_0_1_2_3_1, f2436_done_r8_0_1_2_3_2, f2436_done_r8_0_1_2_3_3, f2436_done_r8_0_1_2_3_4, f2436_done_r8_0_1_2_3_5]
def f2436_state_r8_0_1_2_4 : CutState := ⟨14,[4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_0_1_2_4 : frontier 4 1 f2436_state_r8_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_4 : cutEval 4 f2436_state_r8_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_4]
  rfl
def f2436_state_r8_0_1_2 : CutState := ⟨15,[4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_0_1_2 : frontier 4 1 f2436_state_r8_0_1_2 = [f2436_state_r8_0_1_2_0, f2436_state_r8_0_1_2_1, f2436_state_r8_0_1_2_2, f2436_state_r8_0_1_2_3, f2436_state_r8_0_1_2_4] := by decide +kernel
theorem f2436_done_r8_0_1_2 : cutEval 4 f2436_state_r8_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2]
  simp [f2436_done_r8_0_1_2_0, f2436_done_r8_0_1_2_1, f2436_done_r8_0_1_2_2, f2436_done_r8_0_1_2_3, f2436_done_r8_0_1_2_4]
end ShanDenseSearch
