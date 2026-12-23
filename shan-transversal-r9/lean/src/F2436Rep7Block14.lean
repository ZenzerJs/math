import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block11
import F2436Rep7Block12
import F2436Rep7Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_1_2_3_4 : CutState := ⟨13,[8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_2_3_4 : frontier 4 1 f2436_state_r7_0_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_3_4 : cutEval 4 f2436_state_r7_0_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_3_4]
  rfl
def f2436_state_r7_0_1_2_3 : CutState := ⟨14,[8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_2_3 : frontier 4 1 f2436_state_r7_0_1_2_3 = [f2436_state_r7_0_1_2_3_0, f2436_state_r7_0_1_2_3_1, f2436_state_r7_0_1_2_3_2, f2436_state_r7_0_1_2_3_3, f2436_state_r7_0_1_2_3_4] := by decide +kernel
theorem f2436_done_r7_0_1_2_3 : cutEval 4 f2436_state_r7_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_3]
  simp [f2436_done_r7_0_1_2_3_0, f2436_done_r7_0_1_2_3_1, f2436_done_r7_0_1_2_3_2, f2436_done_r7_0_1_2_3_3, f2436_done_r7_0_1_2_3_4]
def f2436_state_r7_0_1_2_4 : CutState := ⟨14,[2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r7_0_1_2_4 : frontier 4 1 f2436_state_r7_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_4 : cutEval 4 f2436_state_r7_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_4]
  rfl
def f2436_state_r7_0_1_2 : CutState := ⟨15,[2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r7_0_1_2 : frontier 4 1 f2436_state_r7_0_1_2 = [f2436_state_r7_0_1_2_0, f2436_state_r7_0_1_2_1, f2436_state_r7_0_1_2_2, f2436_state_r7_0_1_2_3, f2436_state_r7_0_1_2_4] := by decide +kernel
theorem f2436_done_r7_0_1_2 : cutEval 4 f2436_state_r7_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2]
  simp [f2436_done_r7_0_1_2_0, f2436_done_r7_0_1_2_1, f2436_done_r7_0_1_2_2, f2436_done_r7_0_1_2_3, f2436_done_r7_0_1_2_4]
def f2436_state_r7_0_1_3_0 : CutState := ⟨14,[8705,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_3_0 : frontier 4 3 f2436_state_r7_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r7_0_1_3_0 : cutEval 4 f2436_state_r7_0_1_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_1_3_0]
  rfl
def f2436_state_r7_0_1_3_1 : CutState := ⟨14,[8706,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[1044]),(false,[548]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_3_1 : frontier 4 5 f2436_state_r7_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_1_3_1 : cutEval 4 f2436_state_r7_0_1_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_1_3_1]
  rfl
def f2436_state_r7_0_1_3_2 : CutState := ⟨14,[8712,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r7_0_1_3_2 : frontier 4 4 f2436_state_r7_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_1_3_2 : cutEval 4 f2436_state_r7_0_1_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_1_3_2]
  rfl
def f2436_state_r7_0_1_3_3 : CutState := ⟨14,[8736,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_3_3 : frontier 4 6 f2436_state_r7_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_1_3_3 : cutEval 4 f2436_state_r7_0_1_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_1_3_3]
  rfl
end ShanDenseSearch
