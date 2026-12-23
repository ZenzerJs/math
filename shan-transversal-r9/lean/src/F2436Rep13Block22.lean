import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block21
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_3_1_0 : CutState := ⟨14,[4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_0_3_1_0 : frontier 4 1 f2436_state_r13_0_3_1_0 = [f2436_state_r13_0_3_1_0_0, f2436_state_r13_0_3_1_0_1, f2436_state_r13_0_3_1_0_2, f2436_state_r13_0_3_1_0_3, f2436_state_r13_0_3_1_0_4, f2436_state_r13_0_3_1_0_5] := by decide +kernel
theorem f2436_done_r13_0_3_1_0 : cutEval 4 f2436_state_r13_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_1_0]
  simp [f2436_done_r13_0_3_1_0_0, f2436_done_r13_0_3_1_0_1, f2436_done_r13_0_3_1_0_2, f2436_done_r13_0_3_1_0_3, f2436_done_r13_0_3_1_0_4, f2436_done_r13_0_3_1_0_5]
def f2436_state_r13_0_3_1_1 : CutState := ⟨14,[4624,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6176]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[196,324,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r13_0_3_1_1 : frontier 4 3 f2436_state_r13_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_3_1_1 : cutEval 4 f2436_state_r13_0_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_1_1]
  rfl
def f2436_state_r13_0_3_1_2 : CutState := ⟨14,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r13_0_3_1_2 : frontier 4 1 f2436_state_r13_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_3_1_2 : cutEval 4 f2436_state_r13_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_1_2]
  rfl
def f2436_state_r13_0_3_1 : CutState := ⟨15,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r13_0_3_1 : frontier 4 1 f2436_state_r13_0_3_1 = [f2436_state_r13_0_3_1_0, f2436_state_r13_0_3_1_1, f2436_state_r13_0_3_1_2] := by decide +kernel
theorem f2436_done_r13_0_3_1 : cutEval 4 f2436_state_r13_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_1]
  simp [f2436_done_r13_0_3_1_0, f2436_done_r13_0_3_1_1, f2436_done_r13_0_3_1_2]
def f2436_state_r13_0_3_2_0_0 : CutState := ⟨13,[9217,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_3_2_0_0 : frontier 4 5 f2436_state_r13_0_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_3_2_0_0 : cutEval 4 f2436_state_r13_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_3_2_0_0]
  rfl
def f2436_state_r13_0_3_2_0_1 : CutState := ⟨13,[9218,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,530,2066,4114]),(false,[162,290,2082]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044]),(false,[164,292,1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_3_2_0_1 : frontier 4 3 f2436_state_r13_0_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_3_2_0_1 : cutEval 4 f2436_state_r13_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_2_0_1]
  rfl
def f2436_state_r13_0_3_2_0_2 : CutState := ⟨13,[9220,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042]),(false,[162,290,1058,8226]),(false,[]),(false,[140,268,4108]),(false,[148,532,2068,4116]),(false,[164,292,2084]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_3_2_0_2 : frontier 4 3 f2436_state_r13_0_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_3_2_0_2 : cutEval 4 f2436_state_r13_0_3_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_2_0_2]
  rfl
def f2436_state_r13_0_3_2_0_3 : CutState := ⟨13,[9224,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r13_0_3_2_0_3 : frontier 4 4 f2436_state_r13_0_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_3_2_0_3 : cutEval 4 f2436_state_r13_0_3_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_3_2_0_3]
  rfl
end ShanDenseSearch
