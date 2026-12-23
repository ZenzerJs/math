import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block10
import F2436Rep11Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_1_0 : CutState := ⟨15,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r11_0_1_0 : frontier 4 1 f2436_state_r11_0_1_0 = [f2436_state_r11_0_1_0_0, f2436_state_r11_0_1_0_1, f2436_state_r11_0_1_0_2] := by decide +kernel
theorem f2436_done_r11_0_1_0 : cutEval 4 f2436_state_r11_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_0]
  simp [f2436_done_r11_0_1_0_0, f2436_done_r11_0_1_0_1, f2436_done_r11_0_1_0_2]
def f2436_state_r11_0_1_1_0_0 : CutState := ⟨13,[8705,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_0_1_1_0_0 : frontier 4 1 f2436_state_r11_0_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_0_0 : cutEval 4 f2436_state_r11_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_1_0_0]
  rfl
def f2436_state_r11_0_1_1_0_1 : CutState := ⟨13,[8706,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_0_1_1_0_1 : frontier 4 4 f2436_state_r11_0_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_0_1 : cutEval 4 f2436_state_r11_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_1_0_1]
  rfl
def f2436_state_r11_0_1_1_0_2 : CutState := ⟨13,[8720,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[1060]),(false,[196,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r11_0_1_1_0_2 : frontier 4 3 f2436_state_r11_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_0_2 : cutEval 4 f2436_state_r11_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_1_1_0_2]
  rfl
def f2436_state_r11_0_1_1_0_3 : CutState := ⟨13,[8736,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[164,1060,4132]),(false,[196,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_0_1_1_0_3 : frontier 4 4 f2436_state_r11_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_0_3 : cutEval 4 f2436_state_r11_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_1_0_3]
  rfl
def f2436_state_r11_0_1_1_0_4 : CutState := ⟨13,[4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_0_1_1_0_4 : frontier 4 1 f2436_state_r11_0_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_0_4 : cutEval 4 f2436_state_r11_0_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_1_0_4]
  rfl
def f2436_state_r11_0_1_1_0 : CutState := ⟨14,[4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r11_0_1_1_0 : frontier 4 1 f2436_state_r11_0_1_1_0 = [f2436_state_r11_0_1_1_0_0, f2436_state_r11_0_1_1_0_1, f2436_state_r11_0_1_1_0_2, f2436_state_r11_0_1_1_0_3, f2436_state_r11_0_1_1_0_4] := by decide +kernel
theorem f2436_done_r11_0_1_1_0 : cutEval 4 f2436_state_r11_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_1_0]
  simp [f2436_done_r11_0_1_1_0_0, f2436_done_r11_0_1_1_0_1, f2436_done_r11_0_1_1_0_2, f2436_done_r11_0_1_1_0_3, f2436_done_r11_0_1_1_0_4]
def f2436_state_r11_0_1_1_1 : CutState := ⟨14,[2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r11_0_1_1_1 : frontier 4 1 f2436_state_r11_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_1_1 : cutEval 4 f2436_state_r11_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_1_1]
  rfl
end ShanDenseSearch
