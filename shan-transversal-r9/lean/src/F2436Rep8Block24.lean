import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block21
import F2436Rep8Block22
import F2436Rep8Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_0_3_5 : CutState := ⟨13,[8736,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_0_3_5 : frontier 4 1 f2436_state_r8_0_1_0_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_3_5 : cutEval 4 f2436_state_r8_0_1_0_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_3_5]
  rfl
def f2436_state_r8_0_1_0_3 : CutState := ⟨14,[8736,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_1_0_3 : frontier 4 1 f2436_state_r8_0_1_0_3 = [f2436_state_r8_0_1_0_3_0, f2436_state_r8_0_1_0_3_1, f2436_state_r8_0_1_0_3_2, f2436_state_r8_0_1_0_3_3, f2436_state_r8_0_1_0_3_4, f2436_state_r8_0_1_0_3_5] := by decide +kernel
theorem f2436_done_r8_0_1_0_3 : cutEval 4 f2436_state_r8_0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_3]
  simp [f2436_done_r8_0_1_0_3_0, f2436_done_r8_0_1_0_3_1, f2436_done_r8_0_1_0_3_2, f2436_done_r8_0_1_0_3_3, f2436_done_r8_0_1_0_3_4, f2436_done_r8_0_1_0_3_5]
def f2436_state_r8_0_1_0_4 : CutState := ⟨14,[4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_0_1_0_4 : frontier 4 1 f2436_state_r8_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_4 : cutEval 4 f2436_state_r8_0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0_4]
  rfl
def f2436_state_r8_0_1_0 : CutState := ⟨15,[4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_0_1_0 : frontier 4 1 f2436_state_r8_0_1_0 = [f2436_state_r8_0_1_0_0, f2436_state_r8_0_1_0_1, f2436_state_r8_0_1_0_2, f2436_state_r8_0_1_0_3, f2436_state_r8_0_1_0_4] := by decide +kernel
theorem f2436_done_r8_0_1_0 : cutEval 4 f2436_state_r8_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_0]
  simp [f2436_done_r8_0_1_0_0, f2436_done_r8_0_1_0_1, f2436_done_r8_0_1_0_2, f2436_done_r8_0_1_0_3, f2436_done_r8_0_1_0_4]
def f2436_state_r8_0_1_1 : CutState := ⟨15,[4610,2564,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_0_1_1 : frontier 4 4 f2436_state_r8_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_1 : cutEval 4 f2436_state_r8_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_1]
  rfl
def f2436_state_r8_0_1_2_0_0_0 : CutState := ⟨12,[10248,9218,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036]),(false,[276,1044,8212]),(false,[292,1060,8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_2_0_0_0 : frontier 4 3 f2436_state_r8_0_1_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_0_0 : cutEval 4 f2436_state_r8_0_1_2_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_2_0_0_0]
  rfl
def f2436_state_r8_0_1_2_0_0_1 : CutState := ⟨12,[10256,9218,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[530,4114]),(false,[2082]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044]),(false,[292,8228]),(false,[8260]),(false,[592,1104,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_2_0_0_1 : frontier 4 4 f2436_state_r8_0_1_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_0_1 : cutEval 4 f2436_state_r8_0_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_2_0_0_1]
  rfl
def f2436_state_r8_0_1_2_0_0_2 : CutState := ⟨12,[10272,9218,8705,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[2066]),(false,[546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[276,8212]),(false,[292,1060]),(false,[8260]),(false,[2128]),(false,[608,1120,4192])],0,11⟩
theorem f2436_children_r8_0_1_2_0_0_2 : frontier 4 4 f2436_state_r8_0_1_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_0_0_2 : cutEval 4 f2436_state_r8_0_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_2_0_0_2]
  rfl
end ShanDenseSearch
