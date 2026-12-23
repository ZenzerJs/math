import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_3_0_2_2 : CutState := ⟨13,[9220,8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042]),(false,[162,290,1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,532,2068,4116]),(false,[164,292,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r4_0_3_0_2_2 : frontier 4 3 f2436_state_r4_0_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_2_2 : cutEval 4 f2436_state_r4_0_3_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_3_0_2_2]
  rfl
def f2436_state_r4_0_3_0_2_3 : CutState := ⟨13,[9248,8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042]),(false,[162,290,2082]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044]),(false,[164,292,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[])],1,11⟩
theorem f2436_children_r4_0_3_0_2_3 : frontier 4 2 f2436_state_r4_0_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_2_3 : cutEval 4 f2436_state_r4_0_3_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_3_0_2_3]
  rfl
def f2436_state_r4_0_3_0_2_4 : CutState := ⟨13,[8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_0_3_0_2_4 : frontier 4 1 f2436_state_r4_0_3_0_2_4 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_2_4 : cutEval 4 f2436_state_r4_0_3_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_2_4]
  rfl
def f2436_state_r4_0_3_0_2 : CutState := ⟨14,[8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_0_3_0_2 : frontier 4 1 f2436_state_r4_0_3_0_2 = [f2436_state_r4_0_3_0_2_0, f2436_state_r4_0_3_0_2_1, f2436_state_r4_0_3_0_2_2, f2436_state_r4_0_3_0_2_3, f2436_state_r4_0_3_0_2_4] := by decide +kernel
theorem f2436_done_r4_0_3_0_2 : cutEval 4 f2436_state_r4_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_2]
  simp [f2436_done_r4_0_3_0_2_0, f2436_done_r4_0_3_0_2_1, f2436_done_r4_0_3_0_2_2, f2436_done_r4_0_3_0_2_3, f2436_done_r4_0_3_0_2_4]
def f2436_state_r4_0_3_0_3_0_0 : CutState := ⟨12,[6152,9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,268,524,1036,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196]),(false,[592]),(false,[352,2144])],0,11⟩
theorem f2436_children_r4_0_3_0_3_0_0 : frontier 4 5 f2436_state_r4_0_3_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_0_0 : cutEval 4 f2436_state_r4_0_3_0_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_0_0]
  rfl
def f2436_state_r4_0_3_0_3_0_1 : CutState := ⟨12,[6160,9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,2082]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,2084]),(false,[196]),(false,[592,1104]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_0_3_0_3_0_1 : frontier 4 5 f2436_state_r4_0_3_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_0_1 : cutEval 4 f2436_state_r4_0_3_0_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_0_1]
  rfl
def f2436_state_r4_0_3_0_3_0_2 : CutState := ⟨12,[6176,9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290,1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292,1060]),(false,[196]),(false,[592]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r4_0_3_0_3_0_2 : frontier 4 4 f2436_state_r4_0_3_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_0_2 : cutEval 4 f2436_state_r4_0_3_0_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_3_0_3_0_2]
  rfl
def f2436_state_r4_0_3_0_3_0_3 : CutState := ⟨12,[9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_0_3_0_3_0_3 : frontier 4 1 f2436_state_r4_0_3_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_0_3 : cutEval 4 f2436_state_r4_0_3_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_3_0_3]
  rfl
end ShanDenseSearch
