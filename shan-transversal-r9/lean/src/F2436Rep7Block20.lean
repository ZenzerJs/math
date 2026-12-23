import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_2_3_1 : CutState := ⟨14,[8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_2_3_1 : frontier 4 6 f2436_state_r7_0_2_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_2_3_1 : cutEval 4 f2436_state_r7_0_2_3_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_2_3_1]
  rfl
def f2436_state_r7_0_2_3_2 : CutState := ⟨14,[8708,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_2_3_2 : frontier 4 7 f2436_state_r7_0_2_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_2_3_2 : cutEval 4 f2436_state_r7_0_2_3_2 = false := by
  rw [← frontier_correct 4 7, f2436_children_r7_0_2_3_2]
  rfl
def f2436_state_r7_0_2_3_3 : CutState := ⟨14,[8736,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_2_3_3 : frontier 4 6 f2436_state_r7_0_2_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_2_3_3 : cutEval 4 f2436_state_r7_0_2_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_2_3_3]
  rfl
def f2436_state_r7_0_2_3_4 : CutState := ⟨14,[2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,11⟩
theorem f2436_children_r7_0_2_3_4 : frontier 4 1 f2436_state_r7_0_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_2_3_4 : cutEval 4 f2436_state_r7_0_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_2_3_4]
  rfl
def f2436_state_r7_0_2_3 : CutState := ⟨15,[2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,11⟩
theorem f2436_children_r7_0_2_3 : frontier 4 1 f2436_state_r7_0_2_3 = [f2436_state_r7_0_2_3_0, f2436_state_r7_0_2_3_1, f2436_state_r7_0_2_3_2, f2436_state_r7_0_2_3_3, f2436_state_r7_0_2_3_4] := by decide +kernel
theorem f2436_done_r7_0_2_3 : cutEval 4 f2436_state_r7_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_2_3]
  simp [f2436_done_r7_0_2_3_0, f2436_done_r7_0_2_3_1, f2436_done_r7_0_2_3_2, f2436_done_r7_0_2_3_3, f2436_done_r7_0_2_3_4]
def f2436_state_r7_0_2_4_0 : CutState := ⟨14,[8705,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_0_2_4_0 : frontier 4 4 f2436_state_r7_0_2_4_0 = [] := by decide +kernel
theorem f2436_done_r7_0_2_4_0 : cutEval 4 f2436_state_r7_0_2_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_2_4_0]
  rfl
def f2436_state_r7_0_2_4_1 : CutState := ⟨14,[8706,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_0_2_4_1 : frontier 4 6 f2436_state_r7_0_2_4_1 = [] := by decide +kernel
theorem f2436_done_r7_0_2_4_1 : cutEval 4 f2436_state_r7_0_2_4_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_2_4_1]
  rfl
def f2436_state_r7_0_2_4_2_0 : CutState := ⟨13,[9217,8708,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,324]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_2_4_2_0 : frontier 4 7 f2436_state_r7_0_2_4_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_2_4_2_0 : cutEval 4 f2436_state_r7_0_2_4_2_0 = false := by
  rw [← frontier_correct 4 7, f2436_children_r7_0_2_4_2_0]
  rfl
end ShanDenseSearch
