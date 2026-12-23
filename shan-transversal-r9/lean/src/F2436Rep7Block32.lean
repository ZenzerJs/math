import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_4_0_0 : CutState := ⟨13,[9218,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066]),(false,[162,290]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_0_0 : frontier 4 4 f2436_state_r7_0_3_4_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_0 : cutEval 4 f2436_state_r7_0_3_4_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_0_0]
  rfl
def f2436_state_r7_0_3_4_0_1 : CutState := ⟨13,[9220,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_0_1 : frontier 4 4 f2436_state_r7_0_3_4_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_1 : cutEval 4 f2436_state_r7_0_3_4_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_0_1]
  rfl
def f2436_state_r7_0_3_4_0_2_0 : CutState := ⟨12,[6146,9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[530]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[292]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_0_3_4_0_2_0 : frontier 4 5 f2436_state_r7_0_3_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_2_0 : cutEval 4 f2436_state_r7_0_3_4_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_4_0_2_0]
  rfl
def f2436_state_r7_0_3_4_0_2_1 : CutState := ⟨12,[6148,9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[290]),(false,[]),(false,[140,268,524]),(false,[532]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_0_3_4_0_2_1 : frontier 4 4 f2436_state_r7_0_3_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_2_1 : cutEval 4 f2436_state_r7_0_3_4_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_0_2_1]
  rfl
def f2436_state_r7_0_3_4_0_2_2 : CutState := ⟨12,[6152,9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r7_0_3_4_0_2_2 : frontier 4 4 f2436_state_r7_0_3_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_2_2 : cutEval 4 f2436_state_r7_0_3_4_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_0_2_2]
  rfl
def f2436_state_r7_0_3_4_0_2_3 : CutState := ⟨12,[9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_0_2_3 : frontier 4 1 f2436_state_r7_0_3_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_2_3 : cutEval 4 f2436_state_r7_0_3_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_0_2_3]
  rfl
def f2436_state_r7_0_3_4_0_2 : CutState := ⟨13,[9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_0_2 : frontier 4 1 f2436_state_r7_0_3_4_0_2 = [f2436_state_r7_0_3_4_0_2_0, f2436_state_r7_0_3_4_0_2_1, f2436_state_r7_0_3_4_0_2_2, f2436_state_r7_0_3_4_0_2_3] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_2 : cutEval 4 f2436_state_r7_0_3_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_0_2]
  simp [f2436_done_r7_0_3_4_0_2_0, f2436_done_r7_0_3_4_0_2_1, f2436_done_r7_0_3_4_0_2_2, f2436_done_r7_0_3_4_0_2_3]
def f2436_state_r7_0_3_4_0_3 : CutState := ⟨13,[9248,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292]),(false,[8260]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r7_0_3_4_0_3 : frontier 4 1 f2436_state_r7_0_3_4_0_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_0_3 : cutEval 4 f2436_state_r7_0_3_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_0_3]
  rfl
end ShanDenseSearch
