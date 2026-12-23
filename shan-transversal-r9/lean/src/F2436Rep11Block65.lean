import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_1_1 : CutState := ⟨14,[4610,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[]),(false,[]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_1_2_1_1 : frontier 4 1 f2436_state_r11_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_1 : cutEval 4 f2436_state_r11_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_1]
  rfl
def f2436_state_r11_1_2_1_2_0_0 : CutState := ⟨12,[9218,8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r11_1_2_1_2_0_0 : frontier 4 4 f2436_state_r11_1_2_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0_0 : cutEval 4 f2436_state_r11_1_2_1_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_2_0_0]
  rfl
def f2436_state_r11_1_2_1_2_0_1 : CutState := ⟨12,[9220,8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,2065,4113]),(false,[289,1057,2081,4129]),(false,[138,1034]),(false,[530]),(false,[546]),(false,[578]),(false,[140]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[]),(false,[1104]),(false,[1120])],0,11⟩
theorem f2436_children_r11_1_2_1_2_0_1 : frontier 4 3 f2436_state_r11_1_2_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0_1 : cutEval 4 f2436_state_r11_1_2_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_1_2_0_1]
  rfl
def f2436_state_r11_1_2_1_2_0_2 : CutState := ⟨12,[9232,8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[289,1057,2081,4129]),(false,[138,1034]),(false,[530,4114]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[148,276,4116]),(false,[292,8228]),(false,[8260]),(false,[208]),(false,[1120])],0,11⟩
theorem f2436_children_r11_1_2_1_2_0_2 : frontier 4 4 f2436_state_r11_1_2_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0_2 : cutEval 4 f2436_state_r11_1_2_1_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_2_0_2]
  rfl
def f2436_state_r11_1_2_1_2_0_3 : CutState := ⟨12,[9248,8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,2065,4113]),(false,[161,289,2081,4129]),(false,[138,1034]),(false,[530]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,4132]),(false,[8260]),(false,[1104]),(false,[224])],0,11⟩
theorem f2436_children_r11_1_2_1_2_0_3 : frontier 4 4 f2436_state_r11_1_2_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0_3 : cutEval 4 f2436_state_r11_1_2_1_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_2_0_3]
  rfl
def f2436_state_r11_1_2_1_2_0_4 : CutState := ⟨12,[8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r11_1_2_1_2_0_4 : frontier 4 1 f2436_state_r11_1_2_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0_4 : cutEval 4 f2436_state_r11_1_2_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_2_0_4]
  rfl
def f2436_state_r11_1_2_1_2_0 : CutState := ⟨13,[8705,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r11_1_2_1_2_0 : frontier 4 1 f2436_state_r11_1_2_1_2_0 = [f2436_state_r11_1_2_1_2_0_0, f2436_state_r11_1_2_1_2_0_1, f2436_state_r11_1_2_1_2_0_2, f2436_state_r11_1_2_1_2_0_3, f2436_state_r11_1_2_1_2_0_4] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_0 : cutEval 4 f2436_state_r11_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_2_0]
  simp [f2436_done_r11_1_2_1_2_0_0, f2436_done_r11_1_2_1_2_0_1, f2436_done_r11_1_2_1_2_0_2, f2436_done_r11_1_2_1_2_0_3, f2436_done_r11_1_2_1_2_0_4]
def f2436_state_r11_1_2_1_2_1 : CutState := ⟨13,[8706,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[4114]),(false,[4130]),(false,[4162]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r11_1_2_1_2_1 : frontier 4 3 f2436_state_r11_1_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_2_1 : cutEval 4 f2436_state_r11_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_1_2_1]
  rfl
end ShanDenseSearch
