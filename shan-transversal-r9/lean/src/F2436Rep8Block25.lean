import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_2_0_0_3 : CutState := ⟨12,[9218,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[292,1060,8228]),(false,[8260]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_0_0_3 : frontier 4 1 f2436_state_r8_0_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_0_3 : cutEval 4 f2436_state_r8_0_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_0_0_3]
  rfl
def f2436_state_r8_0_1_2_0_0 : CutState := ⟨13,[9218,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[292,1060,8228]),(false,[8260]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_0_0 : frontier 4 1 f2436_state_r8_0_1_2_0_0 = [f2436_state_r8_0_1_2_0_0_0, f2436_state_r8_0_1_2_0_0_1, f2436_state_r8_0_1_2_0_0_2, f2436_state_r8_0_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_0 : cutEval 4 f2436_state_r8_0_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_0_0]
  simp [f2436_done_r8_0_1_2_0_0_0, f2436_done_r8_0_1_2_0_0_1, f2436_done_r8_0_1_2_0_0_2, f2436_done_r8_0_1_2_0_0_3]
def f2436_state_r8_0_1_2_0_1 : CutState := ⟨13,[9220,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[546]),(false,[]),(false,[140,268]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_0_1 : frontier 4 1 f2436_state_r8_0_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_1 : cutEval 4 f2436_state_r8_0_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_0_1]
  rfl
def f2436_state_r8_0_1_2_0_2 : CutState := ⟨13,[9224,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_0_2 : frontier 4 2 f2436_state_r8_0_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_2 : cutEval 4 f2436_state_r8_0_1_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_1_2_0_2]
  rfl
def f2436_state_r8_0_1_2_0_3 : CutState := ⟨13,[9232,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,4116]),(false,[292,1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_1_2_0_3 : frontier 4 5 f2436_state_r8_0_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_3 : cutEval 4 f2436_state_r8_0_1_2_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_0_3]
  rfl
def f2436_state_r8_0_1_2_0_4 : CutState := ⟨13,[9248,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[530]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292,4132]),(false,[8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_0_4 : frontier 4 5 f2436_state_r8_0_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_4 : cutEval 4 f2436_state_r8_0_1_2_0_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_0_4]
  rfl
def f2436_state_r8_0_1_2_0_5 : CutState := ⟨13,[8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_0_5 : frontier 4 1 f2436_state_r8_0_1_2_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_5 : cutEval 4 f2436_state_r8_0_1_2_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_0_5]
  rfl
def f2436_state_r8_0_1_2_0 : CutState := ⟨14,[8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_2_0 : frontier 4 1 f2436_state_r8_0_1_2_0 = [f2436_state_r8_0_1_2_0_0, f2436_state_r8_0_1_2_0_1, f2436_state_r8_0_1_2_0_2, f2436_state_r8_0_1_2_0_3, f2436_state_r8_0_1_2_0_4, f2436_state_r8_0_1_2_0_5] := by decide +kernel
theorem f2436_done_r8_0_1_2_0 : cutEval 4 f2436_state_r8_0_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_0]
  simp [f2436_done_r8_0_1_2_0_0, f2436_done_r8_0_1_2_0_1, f2436_done_r8_0_1_2_0_2, f2436_done_r8_0_1_2_0_3, f2436_done_r8_0_1_2_0_4, f2436_done_r8_0_1_2_0_5]
end ShanDenseSearch
