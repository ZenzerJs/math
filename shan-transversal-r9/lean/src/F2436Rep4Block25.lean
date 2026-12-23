import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_3_0_3_0 : CutState := ⟨13,[9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_0_3_0_3_0 : frontier 4 1 f2436_state_r4_0_3_0_3_0 = [f2436_state_r4_0_3_0_3_0_0, f2436_state_r4_0_3_0_3_0_1, f2436_state_r4_0_3_0_3_0_2, f2436_state_r4_0_3_0_3_0_3] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_0 : cutEval 4 f2436_state_r4_0_3_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_3_0]
  simp [f2436_done_r4_0_3_0_3_0_0, f2436_done_r4_0_3_0_3_0_1, f2436_done_r4_0_3_0_3_0_2, f2436_done_r4_0_3_0_3_0_3]
def f2436_state_r4_0_3_0_3_1 : CutState := ⟨13,[9218,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[162,290,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060]),(false,[]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_0_3_0_3_1 : frontier 4 5 f2436_state_r4_0_3_0_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_1 : cutEval 4 f2436_state_r4_0_3_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_1]
  rfl
def f2436_state_r4_0_3_0_3_2 : CutState := ⟨13,[9220,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[164,292,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_0_3_0_3_2 : frontier 4 5 f2436_state_r4_0_3_0_3_2 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_2 : cutEval 4 f2436_state_r4_0_3_0_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_2]
  rfl
def f2436_state_r4_0_3_0_3_3_0 : CutState := ⟨12,[6146,9224,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522]),(false,[530,1042]),(false,[162,290,1058]),(false,[194]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[292,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r4_0_3_0_3_3_0 : frontier 4 5 f2436_state_r4_0_3_0_3_3_0 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_3_0 : cutEval 4 f2436_state_r4_0_3_0_3_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_3_0]
  rfl
def f2436_state_r4_0_3_0_3_3_1 : CutState := ⟨12,[6148,9224,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[290,2082]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[532,1044]),(false,[164,292,1060]),(false,[196]),(false,[592,1104]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r4_0_3_0_3_3_1 : frontier 4 5 f2436_state_r4_0_3_0_3_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_3_1 : cutEval 4 f2436_state_r4_0_3_0_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_3_0_3_3_1]
  rfl
def f2436_state_r4_0_3_0_3_3_2 : CutState := ⟨12,[6152,9224,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,2116,4164]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r4_0_3_0_3_3_2 : frontier 4 4 f2436_state_r4_0_3_0_3_3_2 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_3_2 : cutEval 4 f2436_state_r4_0_3_0_3_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_3_0_3_3_2]
  rfl
def f2436_state_r4_0_3_0_3_3_3 : CutState := ⟨12,[9224,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r4_0_3_0_3_3_3 : frontier 4 1 f2436_state_r4_0_3_0_3_3_3 = [] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_3_3 : cutEval 4 f2436_state_r4_0_3_0_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_3_3_3]
  rfl
def f2436_state_r4_0_3_0_3_3 : CutState := ⟨13,[9224,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r4_0_3_0_3_3 : frontier 4 1 f2436_state_r4_0_3_0_3_3 = [f2436_state_r4_0_3_0_3_3_0, f2436_state_r4_0_3_0_3_3_1, f2436_state_r4_0_3_0_3_3_2, f2436_state_r4_0_3_0_3_3_3] := by decide +kernel
theorem f2436_done_r4_0_3_0_3_3 : cutEval 4 f2436_state_r4_0_3_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_3_0_3_3]
  simp [f2436_done_r4_0_3_0_3_3_0, f2436_done_r4_0_3_0_3_3_1, f2436_done_r4_0_3_0_3_3_2, f2436_done_r4_0_3_0_3_3_3]
end ShanDenseSearch
