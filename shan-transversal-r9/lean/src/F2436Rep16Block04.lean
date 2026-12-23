import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_1_2_2 : CutState := ⟨14,[2568,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8706,8736]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[2128,4176]),(false,[608,4192])],2,11⟩
theorem f2436_children_r16_0_1_2_2 : frontier 4 3 f2436_state_r16_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_1_2_2 : cutEval 4 f2436_state_r16_0_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_1_2_2]
  rfl
def f2436_state_r16_0_1_2_3 : CutState := ⟨14,[2592,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712]),(false,[145,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[2128,4176]),(false,[224,1120,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_2_3 : frontier 4 5 f2436_state_r16_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r16_0_1_2_3 : cutEval 4 f2436_state_r16_0_1_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_1_2_3]
  rfl
def f2436_state_r16_0_1_2_4 : CutState := ⟨14,[1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8736]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_2_4 : frontier 4 1 f2436_state_r16_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r16_0_1_2_4 : cutEval 4 f2436_state_r16_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_2_4]
  rfl
def f2436_state_r16_0_1_2 : CutState := ⟨15,[1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2592]),(true,[4612,4616]),(true,[8705,8706,8712,8736]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_2 : frontier 4 1 f2436_state_r16_0_1_2 = [f2436_state_r16_0_1_2_0, f2436_state_r16_0_1_2_1, f2436_state_r16_0_1_2_2, f2436_state_r16_0_1_2_3, f2436_state_r16_0_1_2_4] := by decide +kernel
theorem f2436_done_r16_0_1_2 : cutEval 4 f2436_state_r16_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_2]
  simp [f2436_done_r16_0_1_2_0, f2436_done_r16_0_1_2_1, f2436_done_r16_0_1_2_2, f2436_done_r16_0_1_2_3, f2436_done_r16_0_1_2_4]
def f2436_state_r16_0_1_3_0 : CutState := ⟨14,[2562,1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_3_0 : frontier 4 5 f2436_state_r16_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r16_0_1_3_0 : cutEval 4 f2436_state_r16_0_1_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_1_3_0]
  rfl
def f2436_state_r16_0_1_3_1 : CutState := ⟨14,[2564,1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[8705,8706,8712,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_3_1 : frontier 4 3 f2436_state_r16_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r16_0_1_3_1 : cutEval 4 f2436_state_r16_0_1_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_1_3_1]
  rfl
def f2436_state_r16_0_1_3_2 : CutState := ⟨14,[2568,1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,4176]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r16_0_1_3_2 : frontier 4 3 f2436_state_r16_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r16_0_1_3_2 : cutEval 4 f2436_state_r16_0_1_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_1_3_2]
  rfl
def f2436_state_r16_0_1_3_3 : CutState := ⟨14,[2576,1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712]),(false,[145,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,1104,4176,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r16_0_1_3_3 : frontier 4 5 f2436_state_r16_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r16_0_1_3_3 : cutEval 4 f2436_state_r16_0_1_3_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_1_3_3]
  rfl
end ShanDenseSearch
