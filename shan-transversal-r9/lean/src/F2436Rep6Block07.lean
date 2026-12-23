import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_1_0_5 : CutState := ⟨14,[8705,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_0_1_0_5 : frontier 4 1 f2436_state_r6_0_1_0_5 = [] := by decide +kernel
theorem f2436_done_r6_0_1_0_5 : cutEval 4 f2436_state_r6_0_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_0_5]
  rfl
def f2436_state_r6_0_1_0 : CutState := ⟨15,[8705,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_0_1_0 : frontier 4 1 f2436_state_r6_0_1_0 = [f2436_state_r6_0_1_0_0, f2436_state_r6_0_1_0_1, f2436_state_r6_0_1_0_2, f2436_state_r6_0_1_0_3, f2436_state_r6_0_1_0_4, f2436_state_r6_0_1_0_5] := by decide +kernel
theorem f2436_done_r6_0_1_0 : cutEval 4 f2436_state_r6_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_0]
  simp [f2436_done_r6_0_1_0_0, f2436_done_r6_0_1_0_1, f2436_done_r6_0_1_0_2, f2436_done_r6_0_1_0_3, f2436_done_r6_0_1_0_4, f2436_done_r6_0_1_0_5]
def f2436_state_r6_0_1_1_0 : CutState := ⟨14,[9217,8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r6_0_1_1_0 : frontier 4 6 f2436_state_r6_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_0 : cutEval 4 f2436_state_r6_0_1_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_1_1_0]
  rfl
def f2436_state_r6_0_1_1_1 : CutState := ⟨14,[9220,8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[]),(false,[]),(false,[140,268,4108]),(false,[]),(false,[]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r6_0_1_1_1 : frontier 4 1 f2436_state_r6_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_1 : cutEval 4 f2436_state_r6_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_1_1]
  rfl
def f2436_state_r6_0_1_1_2 : CutState := ⟨14,[9224,8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_1_1_2 : frontier 4 6 f2436_state_r6_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_2 : cutEval 4 f2436_state_r6_0_1_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_1_1_2]
  rfl
def f2436_state_r6_0_1_1_3 : CutState := ⟨14,[9232,8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[208,336,592,2128,4176]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_1_1_3 : frontier 4 1 f2436_state_r6_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_3 : cutEval 4 f2436_state_r6_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_1_3]
  rfl
def f2436_state_r6_0_1_1_4 : CutState := ⟨14,[9248,8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[]),(false,[8260]),(false,[208,336,592,1104,8272]),(false,[224,352,608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_1_1_4 : frontier 4 1 f2436_state_r6_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_4 : cutEval 4 f2436_state_r6_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_1_4]
  rfl
def f2436_state_r6_0_1_1_5 : CutState := ⟨14,[8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_0_1_1_5 : frontier 4 1 f2436_state_r6_0_1_1_5 = [] := by decide +kernel
theorem f2436_done_r6_0_1_1_5 : cutEval 4 f2436_state_r6_0_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_1_5]
  rfl
end ShanDenseSearch
