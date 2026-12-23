import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block02
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_1_0_2 : CutState := ⟨14,[2568,1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8706,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r16_0_1_0_2 : frontier 4 3 f2436_state_r16_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_1_0_2 : cutEval 4 f2436_state_r16_0_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_1_0_2]
  rfl
def f2436_state_r16_0_1_0_3 : CutState := ⟨14,[2576,1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8706,8712,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r16_0_1_0_3 : frontier 4 6 f2436_state_r16_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r16_0_1_0_3 : cutEval 4 f2436_state_r16_0_1_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r16_0_1_0_3]
  rfl
def f2436_state_r16_0_1_0_4 : CutState := ⟨14,[2592,1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8706,8712,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_0_4 : frontier 4 6 f2436_state_r16_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r16_0_1_0_4 : cutEval 4 f2436_state_r16_0_1_0_4 = false := by
  rw [← frontier_correct 4 6, f2436_children_r16_0_1_0_4]
  rfl
def f2436_state_r16_0_1_0_5 : CutState := ⟨14,[1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8706,8712,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_0_5 : frontier 4 1 f2436_state_r16_0_1_0_5 = [] := by decide +kernel
theorem f2436_done_r16_0_1_0_5 : cutEval 4 f2436_state_r16_0_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_0_5]
  rfl
def f2436_state_r16_0_1_0 : CutState := ⟨15,[1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4612,4616]),(true,[8706,8712,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_0 : frontier 4 1 f2436_state_r16_0_1_0 = [f2436_state_r16_0_1_0_0, f2436_state_r16_0_1_0_1, f2436_state_r16_0_1_0_2, f2436_state_r16_0_1_0_3, f2436_state_r16_0_1_0_4, f2436_state_r16_0_1_0_5] := by decide +kernel
theorem f2436_done_r16_0_1_0 : cutEval 4 f2436_state_r16_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_0]
  simp [f2436_done_r16_0_1_0_0, f2436_done_r16_0_1_0_1, f2436_done_r16_0_1_0_2, f2436_done_r16_0_1_0_3, f2436_done_r16_0_1_0_4, f2436_done_r16_0_1_0_5]
def f2436_state_r16_0_1_1 : CutState := ⟨15,[1544,8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2576,2592]),(true,[4612]),(true,[8705,8706,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_1 : frontier 4 4 f2436_state_r16_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_1_1 : cutEval 4 f2436_state_r16_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_1_1]
  rfl
def f2436_state_r16_0_1_2_0 : CutState := ⟨14,[2562,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8736]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,8210]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[548,4132]),(false,[2116,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_2_0 : frontier 4 5 f2436_state_r16_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r16_0_1_2_0 : cutEval 4 f2436_state_r16_0_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_1_2_0]
  rfl
def f2436_state_r16_0_1_2_1 : CutState := ⟨14,[2564,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[8705,8706,8712,8736]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],2,11⟩
theorem f2436_children_r16_0_1_2_1 : frontier 4 3 f2436_state_r16_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_0_1_2_1 : cutEval 4 f2436_state_r16_0_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_1_2_1]
  rfl
end ShanDenseSearch
