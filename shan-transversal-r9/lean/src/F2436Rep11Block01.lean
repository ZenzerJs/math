import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_0_1_0 : CutState := ⟨14,[4610,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[9217,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r11_0_0_1_0 : frontier 4 3 f2436_state_r11_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_0 : cutEval 4 f2436_state_r11_0_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_0_1_0]
  rfl
def f2436_state_r11_0_0_1_1_0_0 : CutState := ⟨12,[9220,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140,268]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],0,11⟩
theorem f2436_children_r11_0_0_1_1_0_0 : frontier 4 1 f2436_state_r11_0_0_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0_0 : cutEval 4 f2436_state_r11_0_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_1_1_0_0]
  rfl
def f2436_state_r11_0_0_1_1_0_1 : CutState := ⟨12,[9224,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r11_0_0_1_1_0_1 : frontier 4 5 f2436_state_r11_0_0_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0_1 : cutEval 4 f2436_state_r11_0_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_0_1_1_0_1]
  rfl
def f2436_state_r11_0_0_1_1_0_2 : CutState := ⟨12,[9232,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,2066]),(false,[546]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276]),(false,[292,1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_0_1_1_0_2 : frontier 4 3 f2436_state_r11_0_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0_2 : cutEval 4 f2436_state_r11_0_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_0_1_1_0_2]
  rfl
def f2436_state_r11_0_0_1_1_0_3 : CutState := ⟨12,[9248,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082]),(false,[]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292]),(false,[8260]),(false,[592,1104]),(false,[224,608,2144,4192])],0,11⟩
theorem f2436_children_r11_0_0_1_1_0_3 : frontier 4 3 f2436_state_r11_0_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0_3 : cutEval 4 f2436_state_r11_0_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_0_1_1_0_3]
  rfl
def f2436_state_r11_0_0_1_1_0_4 : CutState := ⟨12,[8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_1_1_0_4 : frontier 4 1 f2436_state_r11_0_0_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0_4 : cutEval 4 f2436_state_r11_0_0_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_1_1_0_4]
  rfl
def f2436_state_r11_0_0_1_1_0 : CutState := ⟨13,[8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_0_0_1_1_0 : frontier 4 1 f2436_state_r11_0_0_1_1_0 = [f2436_state_r11_0_0_1_1_0_0, f2436_state_r11_0_0_1_1_0_1, f2436_state_r11_0_0_1_1_0_2, f2436_state_r11_0_0_1_1_0_3, f2436_state_r11_0_0_1_1_0_4] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_0 : cutEval 4 f2436_state_r11_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_1_1_0]
  simp [f2436_done_r11_0_0_1_1_0_0, f2436_done_r11_0_0_1_1_0_1, f2436_done_r11_0_0_1_1_0_2, f2436_done_r11_0_0_1_1_0_3, f2436_done_r11_0_0_1_1_0_4]
def f2436_state_r11_0_0_1_1_1_0 : CutState := ⟨12,[9217,8720,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_0_1_1_1_0 : frontier 4 3 f2436_state_r11_0_0_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_0_1_1_1_0 : cutEval 4 f2436_state_r11_0_0_1_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_0_1_1_1_0]
  rfl
end ShanDenseSearch
