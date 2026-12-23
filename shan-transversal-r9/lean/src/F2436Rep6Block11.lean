import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_1_3 : CutState := ⟨15,[8720,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r6_0_1_3 : frontier 4 1 f2436_state_r6_0_1_3 = [f2436_state_r6_0_1_3_0, f2436_state_r6_0_1_3_1, f2436_state_r6_0_1_3_2, f2436_state_r6_0_1_3_3, f2436_state_r6_0_1_3_4, f2436_state_r6_0_1_3_5] := by decide +kernel
theorem f2436_done_r6_0_1_3 : cutEval 4 f2436_state_r6_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_3]
  simp [f2436_done_r6_0_1_3_0, f2436_done_r6_0_1_3_1, f2436_done_r6_0_1_3_2, f2436_done_r6_0_1_3_3, f2436_done_r6_0_1_3_4, f2436_done_r6_0_1_3_5]
def f2436_state_r6_0_1_4_0_0 : CutState := ⟨13,[6152,9217,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,8202]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[592]),(false,[224,352,2144,4192])],1,11⟩
theorem f2436_children_r6_0_1_4_0_0 : frontier 4 5 f2436_state_r6_0_1_4_0_0 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_0_0 : cutEval 4 f2436_state_r6_0_1_4_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_1_4_0_0]
  rfl
def f2436_state_r6_0_1_4_0_1 : CutState := ⟨13,[6160,9217,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,4132]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,2144,4192])],1,11⟩
theorem f2436_children_r6_0_1_4_0_1 : frontier 4 5 f2436_state_r6_0_1_4_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_0_1 : cutEval 4 f2436_state_r6_0_1_4_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_1_4_0_1]
  rfl
def f2436_state_r6_0_1_4_0_2 : CutState := ⟨13,[6176,9217,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r6_0_1_4_0_2 : frontier 4 1 f2436_state_r6_0_1_4_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_0_2 : cutEval 4 f2436_state_r6_0_1_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_4_0_2]
  rfl
def f2436_state_r6_0_1_4_0_3 : CutState := ⟨13,[9217,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_1_4_0_3 : frontier 4 1 f2436_state_r6_0_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_0_3 : cutEval 4 f2436_state_r6_0_1_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_4_0_3]
  rfl
def f2436_state_r6_0_1_4_0 : CutState := ⟨14,[9217,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,4132]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_1_4_0 : frontier 4 1 f2436_state_r6_0_1_4_0 = [f2436_state_r6_0_1_4_0_0, f2436_state_r6_0_1_4_0_1, f2436_state_r6_0_1_4_0_2, f2436_state_r6_0_1_4_0_3] := by decide +kernel
theorem f2436_done_r6_0_1_4_0 : cutEval 4 f2436_state_r6_0_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_4_0]
  simp [f2436_done_r6_0_1_4_0_0, f2436_done_r6_0_1_4_0_1, f2436_done_r6_0_1_4_0_2, f2436_done_r6_0_1_4_0_3]
def f2436_state_r6_0_1_4_1 : CutState := ⟨14,[9218,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_1_4_1 : frontier 4 6 f2436_state_r6_0_1_4_1 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_1 : cutEval 4 f2436_state_r6_0_1_4_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_1_4_1]
  rfl
def f2436_state_r6_0_1_4_2 : CutState := ⟨14,[9220,8736,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_0_1_4_2 : frontier 4 1 f2436_state_r6_0_1_4_2 = [] := by decide +kernel
theorem f2436_done_r6_0_1_4_2 : cutEval 4 f2436_state_r6_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_4_2]
  rfl
end ShanDenseSearch
