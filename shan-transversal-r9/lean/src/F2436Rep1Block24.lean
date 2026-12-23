import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block22
import F2436Rep1Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_3_0_2_4 : CutState := ⟨13,[8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r1_0_3_0_2_4 : frontier 4 1 f2436_state_r1_0_3_0_2_4 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_2_4 : cutEval 4 f2436_state_r1_0_3_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_2_4]
  rfl
def f2436_state_r1_0_3_0_2 : CutState := ⟨14,[8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r1_0_3_0_2 : frontier 4 1 f2436_state_r1_0_3_0_2 = [f2436_state_r1_0_3_0_2_0, f2436_state_r1_0_3_0_2_1, f2436_state_r1_0_3_0_2_2, f2436_state_r1_0_3_0_2_3, f2436_state_r1_0_3_0_2_4] := by decide +kernel
theorem f2436_done_r1_0_3_0_2 : cutEval 4 f2436_state_r1_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_2]
  simp [f2436_done_r1_0_3_0_2_0, f2436_done_r1_0_3_0_2_1, f2436_done_r1_0_3_0_2_2, f2436_done_r1_0_3_0_2_3, f2436_done_r1_0_3_0_2_4]
def f2436_state_r1_0_3_0_3 : CutState := ⟨14,[8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r1_0_3_0_3 : frontier 4 5 f2436_state_r1_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_3 : cutEval 4 f2436_state_r1_0_3_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_3_0_3]
  rfl
def f2436_state_r1_0_3_0_4 : CutState := ⟨14,[4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r1_0_3_0_4 : frontier 4 1 f2436_state_r1_0_3_0_4 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_4 : cutEval 4 f2436_state_r1_0_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_4]
  rfl
def f2436_state_r1_0_3_0 : CutState := ⟨15,[4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r1_0_3_0 : frontier 4 1 f2436_state_r1_0_3_0 = [f2436_state_r1_0_3_0_0, f2436_state_r1_0_3_0_1, f2436_state_r1_0_3_0_2, f2436_state_r1_0_3_0_3, f2436_state_r1_0_3_0_4] := by decide +kernel
theorem f2436_done_r1_0_3_0 : cutEval 4 f2436_state_r1_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0]
  simp [f2436_done_r1_0_3_0_0, f2436_done_r1_0_3_0_1, f2436_done_r1_0_3_0_2, f2436_done_r1_0_3_0_3, f2436_done_r1_0_3_0_4]
def f2436_state_r1_0_3_1_0 : CutState := ⟨14,[8705,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[8260]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_3_1_0 : frontier 4 5 f2436_state_r1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r1_0_3_1_0 : cutEval 4 f2436_state_r1_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_3_1_0]
  rfl
def f2436_state_r1_0_3_1_1 : CutState := ⟨14,[8706,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044]),(false,[]),(false,[8260]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_3_1_1 : frontier 4 3 f2436_state_r1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r1_0_3_1_1 : cutEval 4 f2436_state_r1_0_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_3_1_1]
  rfl
def f2436_state_r1_0_3_1_2 : CutState := ⟨14,[8708,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042]),(false,[]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_3_1_2 : frontier 4 3 f2436_state_r1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r1_0_3_1_2 : cutEval 4 f2436_state_r1_0_3_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_3_1_2]
  rfl
end ShanDenseSearch
