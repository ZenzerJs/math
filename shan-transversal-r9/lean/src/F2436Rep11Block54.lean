import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block53
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_0_1_1_2_3 : CutState := ⟨12,[9232,8736,4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,8204]),(false,[]),(false,[292]),(false,[324,8260]),(false,[592]),(false,[1120])],0,11⟩
theorem f2436_children_r11_1_0_1_1_2_3 : frontier 4 1 f2436_state_r11_1_0_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_1_2_3 : cutEval 4 f2436_state_r11_1_0_1_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_1_2_3]
  rfl
def f2436_state_r11_1_0_1_1_2_4 : CutState := ⟨12,[8736,4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[4130]),(false,[]),(false,[140,268,1036,8204]),(false,[8212]),(false,[164,292,4132]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_1_1_2_4 : frontier 4 1 f2436_state_r11_1_0_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_1_2_4 : cutEval 4 f2436_state_r11_1_0_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_1_2_4]
  rfl
def f2436_state_r11_1_0_1_1_2 : CutState := ⟨13,[8736,4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[4130]),(false,[]),(false,[140,268,1036,8204]),(false,[8212]),(false,[164,292,4132]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_1_1_2 : frontier 4 1 f2436_state_r11_1_0_1_1_2 = [f2436_state_r11_1_0_1_1_2_0, f2436_state_r11_1_0_1_1_2_1, f2436_state_r11_1_0_1_1_2_2, f2436_state_r11_1_0_1_1_2_3, f2436_state_r11_1_0_1_1_2_4] := by decide +kernel
theorem f2436_done_r11_1_0_1_1_2 : cutEval 4 f2436_state_r11_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_1_2]
  simp [f2436_done_r11_1_0_1_1_2_0, f2436_done_r11_1_0_1_1_2_1, f2436_done_r11_1_0_1_1_2_2, f2436_done_r11_1_0_1_1_2_3, f2436_done_r11_1_0_1_1_2_4]
def f2436_state_r11_1_0_1_1_3 : CutState := ⟨13,[4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_1_1_3 : frontier 4 1 f2436_state_r11_1_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_1_3 : cutEval 4 f2436_state_r11_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_1_3]
  rfl
def f2436_state_r11_1_0_1_1 : CutState := ⟨14,[4616,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_1_1 : frontier 4 1 f2436_state_r11_1_0_1_1 = [f2436_state_r11_1_0_1_1_0, f2436_state_r11_1_0_1_1_1, f2436_state_r11_1_0_1_1_2, f2436_state_r11_1_0_1_1_3] := by decide +kernel
theorem f2436_done_r11_1_0_1_1 : cutEval 4 f2436_state_r11_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_1]
  simp [f2436_done_r11_1_0_1_1_0, f2436_done_r11_1_0_1_1_1, f2436_done_r11_1_0_1_1_2, f2436_done_r11_1_0_1_1_3]
def f2436_state_r11_1_0_1_2 : CutState := ⟨14,[4624,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8736]),(true,[9218,9224,9232]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_1_2 : frontier 4 1 f2436_state_r11_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_2 : cutEval 4 f2436_state_r11_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_2]
  rfl
def f2436_state_r11_1_0_1_3 : CutState := ⟨14,[4640,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720]),(true,[9218,9224,9248]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_1_0_1_3 : frontier 4 1 f2436_state_r11_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_3 : cutEval 4 f2436_state_r11_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_3]
  rfl
def f2436_state_r11_1_0_1_4 : CutState := ⟨14,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r11_1_0_1_4 : frontier 4 1 f2436_state_r11_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_0_1_4 : cutEval 4 f2436_state_r11_1_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_1_4]
  rfl
end ShanDenseSearch
