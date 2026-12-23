import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block24
import F2436Rep8Block31
import F2436Rep8Block37
import F2436Rep8Block38
import F2436Rep8Block40
import F2436Rep8Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_4_2_4 : CutState := ⟨13,[9248,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044]),(false,[164,292]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[])],1,11⟩
theorem f2436_children_r8_0_1_4_2_4 : frontier 4 5 f2436_state_r8_0_1_4_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_4 : cutEval 4 f2436_state_r8_0_1_4_2_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_4_2_4]
  rfl
def f2436_state_r8_0_1_4_2_5 : CutState := ⟨13,[8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_1_4_2_5 : frontier 4 1 f2436_state_r8_0_1_4_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_5 : cutEval 4 f2436_state_r8_0_1_4_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_5]
  rfl
def f2436_state_r8_0_1_4_2 : CutState := ⟨14,[8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_1_4_2 : frontier 4 1 f2436_state_r8_0_1_4_2 = [f2436_state_r8_0_1_4_2_0, f2436_state_r8_0_1_4_2_1, f2436_state_r8_0_1_4_2_2, f2436_state_r8_0_1_4_2_3, f2436_state_r8_0_1_4_2_4, f2436_state_r8_0_1_4_2_5] := by decide +kernel
theorem f2436_done_r8_0_1_4_2 : cutEval 4 f2436_state_r8_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2]
  simp [f2436_done_r8_0_1_4_2_0, f2436_done_r8_0_1_4_2_1, f2436_done_r8_0_1_4_2_2, f2436_done_r8_0_1_4_2_3, f2436_done_r8_0_1_4_2_4, f2436_done_r8_0_1_4_2_5]
def f2436_state_r8_0_1_4_3 : CutState := ⟨14,[8720,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066,4114]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_1_4_3 : frontier 4 6 f2436_state_r8_0_1_4_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_3 : cutEval 4 f2436_state_r8_0_1_4_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_1_4_3]
  rfl
def f2436_state_r8_0_1_4_4 : CutState := ⟨14,[4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r8_0_1_4_4 : frontier 4 1 f2436_state_r8_0_1_4_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_4 : cutEval 4 f2436_state_r8_0_1_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_4]
  rfl
def f2436_state_r8_0_1_4 : CutState := ⟨15,[4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r8_0_1_4 : frontier 4 1 f2436_state_r8_0_1_4 = [f2436_state_r8_0_1_4_0, f2436_state_r8_0_1_4_1, f2436_state_r8_0_1_4_2, f2436_state_r8_0_1_4_3, f2436_state_r8_0_1_4_4] := by decide +kernel
theorem f2436_done_r8_0_1_4 : cutEval 4 f2436_state_r8_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4]
  simp [f2436_done_r8_0_1_4_0, f2436_done_r8_0_1_4_1, f2436_done_r8_0_1_4_2, f2436_done_r8_0_1_4_3, f2436_done_r8_0_1_4_4]
def f2436_state_r8_0_1_5 : CutState := ⟨15,[2564,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r8_0_1_5 : frontier 4 1 f2436_state_r8_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_5 : cutEval 4 f2436_state_r8_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_5]
  rfl
def f2436_state_r8_0_1 : CutState := ⟨16,[2564,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616,4624,4640]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r8_0_1 : frontier 4 1 f2436_state_r8_0_1 = [f2436_state_r8_0_1_0, f2436_state_r8_0_1_1, f2436_state_r8_0_1_2, f2436_state_r8_0_1_3, f2436_state_r8_0_1_4, f2436_state_r8_0_1_5] := by decide +kernel
theorem f2436_done_r8_0_1 : cutEval 4 f2436_state_r8_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1]
  simp [f2436_done_r8_0_1_0, f2436_done_r8_0_1_1, f2436_done_r8_0_1_2, f2436_done_r8_0_1_3, f2436_done_r8_0_1_4, f2436_done_r8_0_1_5]
end ShanDenseSearch
