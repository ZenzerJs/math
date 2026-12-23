import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_1_2_0_3 : CutState := ⟨13,[9217,8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_2_0_3 : frontier 4 1 f2436_state_r0_0_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_2_0_3 : cutEval 4 f2436_state_r0_0_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_2_0_3]
  rfl
def f2436_state_r0_0_1_2_0 : CutState := ⟨14,[9217,8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_2_0 : frontier 4 1 f2436_state_r0_0_1_2_0 = [f2436_state_r0_0_1_2_0_0, f2436_state_r0_0_1_2_0_1, f2436_state_r0_0_1_2_0_2, f2436_state_r0_0_1_2_0_3] := by decide +kernel
theorem f2436_done_r0_0_1_2_0 : cutEval 4 f2436_state_r0_0_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_2_0]
  simp [f2436_done_r0_0_1_2_0_0, f2436_done_r0_0_1_2_0_1, f2436_done_r0_0_1_2_0_2, f2436_done_r0_0_1_2_0_3]
def f2436_state_r0_0_1_2_1 : CutState := ⟨14,[9218,8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036,2060,4108]),(false,[148,532,1044]),(false,[164,548,1060]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_2_1 : frontier 4 3 f2436_state_r0_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_2_1 : cutEval 4 f2436_state_r0_0_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_2_1]
  rfl
def f2436_state_r0_0_1_2_2 : CutState := ⟨14,[9232,8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060,4108]),(false,[148,532,2068,4116]),(false,[164,548,1060]),(false,[196,2116,4164]),(false,[592]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_2_2 : frontier 4 3 f2436_state_r0_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_2_2 : cutEval 4 f2436_state_r0_0_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_2_2]
  rfl
def f2436_state_r0_0_1_2_3 : CutState := ⟨14,[9248,8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,290,2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060,4108]),(false,[148,532,1044]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r0_0_1_2_3 : frontier 4 3 f2436_state_r0_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_2_3 : cutEval 4 f2436_state_r0_0_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_2_3]
  rfl
def f2436_state_r0_0_1_2_4 : CutState := ⟨14,[8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_0_1_2_4 : frontier 4 1 f2436_state_r0_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r0_0_1_2_4 : cutEval 4 f2436_state_r0_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_2_4]
  rfl
def f2436_state_r0_0_1_2 : CutState := ⟨15,[8712,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_0_1_2 : frontier 4 1 f2436_state_r0_0_1_2 = [f2436_state_r0_0_1_2_0, f2436_state_r0_0_1_2_1, f2436_state_r0_0_1_2_2, f2436_state_r0_0_1_2_3, f2436_state_r0_0_1_2_4] := by decide +kernel
theorem f2436_done_r0_0_1_2 : cutEval 4 f2436_state_r0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_2]
  simp [f2436_done_r0_0_1_2_0, f2436_done_r0_0_1_2_1, f2436_done_r0_0_1_2_2, f2436_done_r0_0_1_2_3, f2436_done_r0_0_1_2_4]
def f2436_state_r0_0_1_3_0_0 : CutState := ⟨13,[6152,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196]),(false,[208,336,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_1_3_0_0 : frontier 4 6 f2436_state_r0_0_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_0 : cutEval 4 f2436_state_r0_0_1_3_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_1_3_0_0]
  rfl
end ShanDenseSearch
