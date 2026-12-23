import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block63
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_1_0_1 : CutState := ⟨13,[8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_1_2_1_0_1 : frontier 4 1 f2436_state_r11_1_2_1_0_1 = [f2436_state_r11_1_2_1_0_1_0, f2436_state_r11_1_2_1_0_1_1, f2436_state_r11_1_2_1_0_1_2, f2436_state_r11_1_2_1_0_1_3] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_1 : cutEval 4 f2436_state_r11_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_1]
  simp [f2436_done_r11_1_2_1_0_1_0, f2436_done_r11_1_2_1_0_1_1, f2436_done_r11_1_2_1_0_1_2, f2436_done_r11_1_2_1_0_1_3]
def f2436_state_r11_1_2_1_0_2_0 : CutState := ⟨12,[9217,8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,4132]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r11_1_2_1_0_2_0 : frontier 4 4 f2436_state_r11_1_2_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_2_0 : cutEval 4 f2436_state_r11_1_2_1_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_0_2_0]
  rfl
def f2436_state_r11_1_2_1_0_2_1 : CutState := ⟨12,[9218,8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r11_1_2_1_0_2_1 : frontier 4 4 f2436_state_r11_1_2_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_2_1 : cutEval 4 f2436_state_r11_1_2_1_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_1_0_2_1]
  rfl
def f2436_state_r11_1_2_1_0_2_2 : CutState := ⟨12,[9232,8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[]),(false,[578,4162]),(false,[1036,4108]),(false,[]),(false,[292]),(false,[4164]),(false,[]),(false,[352,1120])],0,11⟩
theorem f2436_children_r11_1_2_1_0_2_2 : frontier 4 1 f2436_state_r11_1_2_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_2_2 : cutEval 4 f2436_state_r11_1_2_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_2_2]
  rfl
def f2436_state_r11_1_2_1_0_2_3 : CutState := ⟨12,[8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r11_1_2_1_0_2_3 : frontier 4 1 f2436_state_r11_1_2_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_2_3 : cutEval 4 f2436_state_r11_1_2_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_2_3]
  rfl
def f2436_state_r11_1_2_1_0_2 : CutState := ⟨13,[8736,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r11_1_2_1_0_2 : frontier 4 1 f2436_state_r11_1_2_1_0_2 = [f2436_state_r11_1_2_1_0_2_0, f2436_state_r11_1_2_1_0_2_1, f2436_state_r11_1_2_1_0_2_2, f2436_state_r11_1_2_1_0_2_3] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_2 : cutEval 4 f2436_state_r11_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_2]
  simp [f2436_done_r11_1_2_1_0_2_0, f2436_done_r11_1_2_1_0_2_1, f2436_done_r11_1_2_1_0_2_2, f2436_done_r11_1_2_1_0_2_3]
def f2436_state_r11_1_2_1_0_3 : CutState := ⟨13,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_1_2_1_0_3 : frontier 4 1 f2436_state_r11_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_1_0_3 : cutEval 4 f2436_state_r11_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0_3]
  rfl
def f2436_state_r11_1_2_1_0 : CutState := ⟨14,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9217,9218,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_1_2_1_0 : frontier 4 1 f2436_state_r11_1_2_1_0 = [f2436_state_r11_1_2_1_0_0, f2436_state_r11_1_2_1_0_1, f2436_state_r11_1_2_1_0_2, f2436_state_r11_1_2_1_0_3] := by decide +kernel
theorem f2436_done_r11_1_2_1_0 : cutEval 4 f2436_state_r11_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_1_0]
  simp [f2436_done_r11_1_2_1_0_0, f2436_done_r11_1_2_1_0_1, f2436_done_r11_1_2_1_0_2, f2436_done_r11_1_2_1_0_3]
end ShanDenseSearch
