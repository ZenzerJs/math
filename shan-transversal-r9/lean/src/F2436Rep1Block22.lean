import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_3_0_0_0 : CutState := ⟨13,[9217,8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_3_0_0_0 : frontier 4 3 f2436_state_r1_0_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_0_0 : cutEval 4 f2436_state_r1_0_3_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_3_0_0_0]
  rfl
def f2436_state_r1_0_3_0_0_1 : CutState := ⟨13,[9220,8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,290,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_3_0_0_1 : frontier 4 1 f2436_state_r1_0_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_0_1 : cutEval 4 f2436_state_r1_0_3_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_0_1]
  rfl
def f2436_state_r1_0_3_0_0_2 : CutState := ⟨13,[9224,8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r1_0_3_0_0_2 : frontier 4 5 f2436_state_r1_0_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_0_2 : cutEval 4 f2436_state_r1_0_3_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_3_0_0_2]
  rfl
def f2436_state_r1_0_3_0_0_3 : CutState := ⟨13,[9248,8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,290,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[]),(false,[]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r1_0_3_0_0_3 : frontier 4 1 f2436_state_r1_0_3_0_0_3 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_0_3 : cutEval 4 f2436_state_r1_0_3_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_0_3]
  rfl
def f2436_state_r1_0_3_0_0_4 : CutState := ⟨13,[8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_0_3_0_0_4 : frontier 4 1 f2436_state_r1_0_3_0_0_4 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_0_4 : cutEval 4 f2436_state_r1_0_3_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_0_4]
  rfl
def f2436_state_r1_0_3_0_0 : CutState := ⟨14,[8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_0_3_0_0 : frontier 4 1 f2436_state_r1_0_3_0_0 = [f2436_state_r1_0_3_0_0_0, f2436_state_r1_0_3_0_0_1, f2436_state_r1_0_3_0_0_2, f2436_state_r1_0_3_0_0_3, f2436_state_r1_0_3_0_0_4] := by decide +kernel
theorem f2436_done_r1_0_3_0_0 : cutEval 4 f2436_state_r1_0_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_0]
  simp [f2436_done_r1_0_3_0_0_0, f2436_done_r1_0_3_0_0_1, f2436_done_r1_0_3_0_0_2, f2436_done_r1_0_3_0_0_3, f2436_done_r1_0_3_0_0_4]
def f2436_state_r1_0_3_0_1_0 : CutState := ⟨13,[9217,8708,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_3_0_1_0 : frontier 4 3 f2436_state_r1_0_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_1_0 : cutEval 4 f2436_state_r1_0_3_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_3_0_1_0]
  rfl
def f2436_state_r1_0_3_0_1_1 : CutState := ⟨13,[9218,8708,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,1044]),(false,[164,292,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_3_0_1_1 : frontier 4 1 f2436_state_r1_0_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r1_0_3_0_1_1 : cutEval 4 f2436_state_r1_0_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_3_0_1_1]
  rfl
end ShanDenseSearch
