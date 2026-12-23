import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block13
import F2436Rep5Block14
import F2436Rep5Block16
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_1_4 : CutState := ⟨15,[2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r5_0_1_4 : frontier 4 1 f2436_state_r5_0_1_4 = [f2436_state_r5_0_1_4_0, f2436_state_r5_0_1_4_1, f2436_state_r5_0_1_4_2, f2436_state_r5_0_1_4_3, f2436_state_r5_0_1_4_4] := by decide +kernel
theorem f2436_done_r5_0_1_4 : cutEval 4 f2436_state_r5_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_4]
  simp [f2436_done_r5_0_1_4_0, f2436_done_r5_0_1_4_1, f2436_done_r5_0_1_4_2, f2436_done_r5_0_1_4_3, f2436_done_r5_0_1_4_4]
def f2436_state_r5_0_1_5 : CutState := ⟨15,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r5_0_1_5 : frontier 4 1 f2436_state_r5_0_1_5 = [] := by decide +kernel
theorem f2436_done_r5_0_1_5 : cutEval 4 f2436_state_r5_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_5]
  rfl
def f2436_state_r5_0_1 : CutState := ⟨16,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r5_0_1 : frontier 4 1 f2436_state_r5_0_1 = [f2436_state_r5_0_1_0, f2436_state_r5_0_1_1, f2436_state_r5_0_1_2, f2436_state_r5_0_1_3, f2436_state_r5_0_1_4, f2436_state_r5_0_1_5] := by decide +kernel
theorem f2436_done_r5_0_1 : cutEval 4 f2436_state_r5_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1]
  simp [f2436_done_r5_0_1_0, f2436_done_r5_0_1_1, f2436_done_r5_0_1_2, f2436_done_r5_0_1_3, f2436_done_r5_0_1_4, f2436_done_r5_0_1_5]
def f2436_state_r5_0_2_0_0_0 : CutState := ⟨13,[9218,8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,4106]),(false,[146,274,4114]),(false,[162,290,4130]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r5_0_2_0_0_0 : frontier 4 1 f2436_state_r5_0_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_2_0_0_0 : cutEval 4 f2436_state_r5_0_2_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_0_0_0]
  rfl
def f2436_state_r5_0_2_0_0_1 : CutState := ⟨13,[9220,8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r5_0_2_0_0_1 : frontier 4 5 f2436_state_r5_0_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_0_0_1 : cutEval 4 f2436_state_r5_0_2_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_0_0_1]
  rfl
def f2436_state_r5_0_2_0_0_2 : CutState := ⟨13,[9232,8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548]),(false,[]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r5_0_2_0_0_2 : frontier 4 5 f2436_state_r5_0_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r5_0_2_0_0_2 : cutEval 4 f2436_state_r5_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_0_0_2]
  rfl
def f2436_state_r5_0_2_0_0_3 : CutState := ⟨13,[9248,8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,4130]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r5_0_2_0_0_3 : frontier 4 5 f2436_state_r5_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r5_0_2_0_0_3 : cutEval 4 f2436_state_r5_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_0_0_3]
  rfl
def f2436_state_r5_0_2_0_0_4 : CutState := ⟨13,[8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r5_0_2_0_0_4 : frontier 4 1 f2436_state_r5_0_2_0_0_4 = [] := by decide +kernel
theorem f2436_done_r5_0_2_0_0_4 : cutEval 4 f2436_state_r5_0_2_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_0_0_4]
  rfl
end ShanDenseSearch
