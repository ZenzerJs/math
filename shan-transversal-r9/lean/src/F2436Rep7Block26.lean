import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block25
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_1_1_4 : CutState := ⟨13,[8706,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r7_0_3_1_1_4 : frontier 4 1 f2436_state_r7_0_3_1_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_1_4 : cutEval 4 f2436_state_r7_0_3_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_1_4]
  rfl
def f2436_state_r7_0_3_1_1 : CutState := ⟨14,[8706,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r7_0_3_1_1 : frontier 4 1 f2436_state_r7_0_3_1_1 = [f2436_state_r7_0_3_1_1_0, f2436_state_r7_0_3_1_1_1, f2436_state_r7_0_3_1_1_2, f2436_state_r7_0_3_1_1_3, f2436_state_r7_0_3_1_1_4] := by decide +kernel
theorem f2436_done_r7_0_3_1_1 : cutEval 4 f2436_state_r7_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_1]
  simp [f2436_done_r7_0_3_1_1_0, f2436_done_r7_0_3_1_1_1, f2436_done_r7_0_3_1_1_2, f2436_done_r7_0_3_1_1_3, f2436_done_r7_0_3_1_1_4]
def f2436_state_r7_0_3_1_2 : CutState := ⟨14,[8712,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r7_0_3_1_2 : frontier 4 6 f2436_state_r7_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_2 : cutEval 4 f2436_state_r7_0_3_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_3_1_2]
  rfl
def f2436_state_r7_0_3_1_3_0 : CutState := ⟨13,[9217,8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r7_0_3_1_3_0 : frontier 4 5 f2436_state_r7_0_3_1_3_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_3_0 : cutEval 4 f2436_state_r7_0_3_1_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_1_3_0]
  rfl
def f2436_state_r7_0_3_1_3_1 : CutState := ⟨13,[9218,8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r7_0_3_1_3_1 : frontier 4 6 f2436_state_r7_0_3_1_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_3_1 : cutEval 4 f2436_state_r7_0_3_1_3_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_3_1_3_1]
  rfl
def f2436_state_r7_0_3_1_3_2 : CutState := ⟨13,[9220,8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,4108]),(false,[]),(false,[164,292]),(false,[196,324,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r7_0_3_1_3_2 : frontier 4 1 f2436_state_r7_0_3_1_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_3_2 : cutEval 4 f2436_state_r7_0_3_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_3_2]
  rfl
def f2436_state_r7_0_3_1_3_3 : CutState := ⟨13,[9224,8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[164,292,1060]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r7_0_3_1_3_3 : frontier 4 3 f2436_state_r7_0_3_1_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_3_3 : cutEval 4 f2436_state_r7_0_3_1_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_3_1_3_3]
  rfl
def f2436_state_r7_0_3_1_3_4 : CutState := ⟨13,[8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r7_0_3_1_3_4 : frontier 4 1 f2436_state_r7_0_3_1_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_3_4 : cutEval 4 f2436_state_r7_0_3_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_3_4]
  rfl
end ShanDenseSearch
