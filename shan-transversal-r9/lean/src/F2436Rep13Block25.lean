import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_3_4_0_3_1_0 : CutState := ⟨11,[145,6148,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[]),(false,[194,2114]),(false,[140,268,524]),(false,[532]),(false,[164,292,1060,8228]),(false,[196]),(false,[592]),(false,[224,1120,8288])],0,10⟩
theorem f2436_children_r13_0_3_4_0_3_1_0 : frontier 4 3 f2436_state_r13_0_3_4_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_1_0 : cutEval 4 f2436_state_r13_0_3_4_0_3_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_4_0_3_1_0]
  rfl
def f2436_state_r13_0_3_4_0_3_1_1 : CutState := ⟨11,[1041,6148,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,524]),(false,[532]),(false,[164,292,1060,8228]),(false,[196]),(false,[592]),(false,[224,352])],0,10⟩
theorem f2436_children_r13_0_3_4_0_3_1_1 : frontier 4 4 f2436_state_r13_0_3_4_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_1_1 : cutEval 4 f2436_state_r13_0_3_4_0_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_3_4_0_3_1_1]
  rfl
def f2436_state_r13_0_3_4_0_3_1_2 : CutState := ⟨11,[6148,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[532]),(false,[164,292,1060,8228]),(false,[196]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r13_0_3_4_0_3_1_2 : frontier 4 3 f2436_state_r13_0_3_4_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_1_2 : cutEval 4 f2436_state_r13_0_3_4_0_3_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_4_0_3_1_2]
  rfl
def f2436_state_r13_0_3_4_0_3_1 : CutState := ⟨12,[6148,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[532]),(false,[164,292,1060,8228]),(false,[196]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r13_0_3_4_0_3_1 : frontier 4 1 f2436_state_r13_0_3_4_0_3_1 = [f2436_state_r13_0_3_4_0_3_1_0, f2436_state_r13_0_3_4_0_3_1_1, f2436_state_r13_0_3_4_0_3_1_2] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_1 : cutEval 4 f2436_state_r13_0_3_4_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_4_0_3_1]
  simp [f2436_done_r13_0_3_4_0_3_1_0, f2436_done_r13_0_3_4_0_3_1_1, f2436_done_r13_0_3_4_0_3_1_2]
def f2436_state_r13_0_3_4_0_3_2 : CutState := ⟨12,[6152,9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r13_0_3_4_0_3_2 : frontier 4 5 f2436_state_r13_0_3_4_0_3_2 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_2 : cutEval 4 f2436_state_r13_0_3_4_0_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_3_4_0_3_2]
  rfl
def f2436_state_r13_0_3_4_0_3_3 : CutState := ⟨12,[9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_3_4_0_3_3 : frontier 4 1 f2436_state_r13_0_3_4_0_3_3 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3_3 : cutEval 4 f2436_state_r13_0_3_4_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_4_0_3_3]
  rfl
def f2436_state_r13_0_3_4_0_3 : CutState := ⟨13,[9224,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_3_4_0_3 : frontier 4 1 f2436_state_r13_0_3_4_0_3 = [f2436_state_r13_0_3_4_0_3_0, f2436_state_r13_0_3_4_0_3_1, f2436_state_r13_0_3_4_0_3_2, f2436_state_r13_0_3_4_0_3_3] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_3 : cutEval 4 f2436_state_r13_0_3_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_4_0_3]
  simp [f2436_done_r13_0_3_4_0_3_0, f2436_done_r13_0_3_4_0_3_1, f2436_done_r13_0_3_4_0_3_2, f2436_done_r13_0_3_4_0_3_3]
def f2436_state_r13_0_3_4_0_4 : CutState := ⟨13,[9248,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,1041]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292]),(false,[196,2116,4164]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r13_0_3_4_0_4 : frontier 4 1 f2436_state_r13_0_3_4_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_3_4_0_4 : cutEval 4 f2436_state_r13_0_3_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_4_0_4]
  rfl
end ShanDenseSearch
