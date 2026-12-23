import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block15
import F2436Rep11Block16
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_1_3_1_3 : CutState := ⟨13,[4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_0_1_3_1_3 : frontier 4 1 f2436_state_r11_0_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_3_1_3 : cutEval 4 f2436_state_r11_0_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_3_1_3]
  rfl
def f2436_state_r11_0_1_3_1 : CutState := ⟨14,[4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_0_1_3_1 : frontier 4 1 f2436_state_r11_0_1_3_1 = [f2436_state_r11_0_1_3_1_0, f2436_state_r11_0_1_3_1_1, f2436_state_r11_0_1_3_1_2, f2436_state_r11_0_1_3_1_3] := by decide +kernel
theorem f2436_done_r11_0_1_3_1 : cutEval 4 f2436_state_r11_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_3_1]
  simp [f2436_done_r11_0_1_3_1_0, f2436_done_r11_0_1_3_1_1, f2436_done_r11_0_1_3_1_2, f2436_done_r11_0_1_3_1_3]
def f2436_state_r11_0_1_3_2 : CutState := ⟨14,[2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_0_1_3_2 : frontier 4 1 f2436_state_r11_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r11_0_1_3_2 : cutEval 4 f2436_state_r11_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_3_2]
  rfl
def f2436_state_r11_0_1_3 : CutState := ⟨15,[2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9224,9232,9248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_0_1_3 : frontier 4 1 f2436_state_r11_0_1_3 = [f2436_state_r11_0_1_3_0, f2436_state_r11_0_1_3_1, f2436_state_r11_0_1_3_2] := by decide +kernel
theorem f2436_done_r11_0_1_3 : cutEval 4 f2436_state_r11_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_3]
  simp [f2436_done_r11_0_1_3_0, f2436_done_r11_0_1_3_1, f2436_done_r11_0_1_3_2]
def f2436_state_r11_0_1_4_0 : CutState := ⟨14,[4612,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[162,1058]),(false,[]),(false,[140,1036,2060]),(false,[2068]),(false,[164,1060]),(false,[196,2116]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r11_0_1_4_0 : frontier 4 1 f2436_state_r11_0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_0 : cutEval 4 f2436_state_r11_0_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_0]
  rfl
def f2436_state_r11_0_1_4_1_0 : CutState := ⟨13,[8705,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r11_0_1_4_1_0 : frontier 4 4 f2436_state_r11_0_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_0 : cutEval 4 f2436_state_r11_0_1_4_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_4_1_0]
  rfl
def f2436_state_r11_0_1_4_1_1_0 : CutState := ⟨12,[9217,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058]),(false,[194,322]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[224,1120,4192])],0,11⟩
theorem f2436_children_r11_0_1_4_1_1_0 : frontier 4 4 f2436_state_r11_0_1_4_1_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1_0 : cutEval 4 f2436_state_r11_0_1_4_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_4_1_1_0]
  rfl
def f2436_state_r11_0_1_4_1_1_1 : CutState := ⟨12,[9224,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290,1058]),(false,[194,322,2114]),(false,[140,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r11_0_1_4_1_1_1 : frontier 4 3 f2436_state_r11_0_1_4_1_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1_1 : cutEval 4 f2436_state_r11_0_1_4_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_1_4_1_1_1]
  rfl
end ShanDenseSearch
