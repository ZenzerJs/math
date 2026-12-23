import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block03
import F2436Rep16Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_1_3_4 : CutState := ⟨14,[1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_3_4 : frontier 4 1 f2436_state_r16_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r16_0_1_3_4 : cutEval 4 f2436_state_r16_0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_3_4]
  rfl
def f2436_state_r16_0_1_3 : CutState := ⟨15,[1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576]),(true,[4612,4616]),(true,[8705,8706,8712,8720]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],3,11⟩
theorem f2436_children_r16_0_1_3 : frontier 4 1 f2436_state_r16_0_1_3 = [f2436_state_r16_0_1_3_0, f2436_state_r16_0_1_3_1, f2436_state_r16_0_1_3_2, f2436_state_r16_0_1_3_3, f2436_state_r16_0_1_3_4] := by decide +kernel
theorem f2436_done_r16_0_1_3 : cutEval 4 f2436_state_r16_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_3]
  simp [f2436_done_r16_0_1_3_0, f2436_done_r16_0_1_3_1, f2436_done_r16_0_1_3_2, f2436_done_r16_0_1_3_3, f2436_done_r16_0_1_3_4]
def f2436_state_r16_0_1_4 : CutState := ⟨15,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r16_0_1_4 : frontier 4 1 f2436_state_r16_0_1_4 = [] := by decide +kernel
theorem f2436_done_r16_0_1_4 : cutEval 4 f2436_state_r16_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1_4]
  rfl
def f2436_state_r16_0_1 : CutState := ⟨16,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[2562,2564,2568,2576,2592]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r16_0_1 : frontier 4 1 f2436_state_r16_0_1 = [f2436_state_r16_0_1_0, f2436_state_r16_0_1_1, f2436_state_r16_0_1_2, f2436_state_r16_0_1_3, f2436_state_r16_0_1_4] := by decide +kernel
theorem f2436_done_r16_0_1 : cutEval 4 f2436_state_r16_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_1]
  simp [f2436_done_r16_0_1_0, f2436_done_r16_0_1_1, f2436_done_r16_0_1_2, f2436_done_r16_0_1_3, f2436_done_r16_0_1_4]
def f2436_state_r16_0_2_0_0 : CutState := ⟨14,[2562,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r16_0_2_0_0 : frontier 4 3 f2436_state_r16_0_2_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_0 : cutEval 4 f2436_state_r16_0_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_0_0]
  rfl
def f2436_state_r16_0_2_0_1 : CutState := ⟨14,[2564,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8706,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r16_0_2_0_1 : frontier 4 3 f2436_state_r16_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_1 : cutEval 4 f2436_state_r16_0_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_0_1]
  rfl
def f2436_state_r16_0_2_0_2_0 : CutState := ⟨13,[4610,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_2_0 : frontier 4 5 f2436_state_r16_0_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_0 : cutEval 4 f2436_state_r16_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_0_2_0]
  rfl
def f2436_state_r16_0_2_0_2_1_0 : CutState := ⟨12,[8706,4612,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[4162]),(false,[140,1036]),(false,[1044,8212]),(false,[1060,8228]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r16_0_2_0_2_1_0 : frontier 4 4 f2436_state_r16_0_2_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_1_0 : cutEval 4 f2436_state_r16_0_2_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_0_2_1_0]
  rfl
end ShanDenseSearch
