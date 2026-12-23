import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block00
import F2436Rep5Block05
import F2436Rep5Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_0_4_1_4 : CutState := ⟨13,[8708,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[164,292,1060]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r5_0_0_4_1_4 : frontier 4 1 f2436_state_r5_0_0_4_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_0_4_1_4 : cutEval 4 f2436_state_r5_0_0_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_4_1_4]
  rfl
def f2436_state_r5_0_0_4_1 : CutState := ⟨14,[8708,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[164,292,1060]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r5_0_0_4_1 : frontier 4 1 f2436_state_r5_0_0_4_1 = [f2436_state_r5_0_0_4_1_0, f2436_state_r5_0_0_4_1_1, f2436_state_r5_0_0_4_1_2, f2436_state_r5_0_0_4_1_3, f2436_state_r5_0_0_4_1_4] := by decide +kernel
theorem f2436_done_r5_0_0_4_1 : cutEval 4 f2436_state_r5_0_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_4_1]
  simp [f2436_done_r5_0_0_4_1_0, f2436_done_r5_0_0_4_1_1, f2436_done_r5_0_0_4_1_2, f2436_done_r5_0_0_4_1_3, f2436_done_r5_0_0_4_1_4]
def f2436_state_r5_0_0_4_2 : CutState := ⟨14,[8712,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r5_0_0_4_2 : frontier 4 3 f2436_state_r5_0_0_4_2 = [] := by decide +kernel
theorem f2436_done_r5_0_0_4_2 : cutEval 4 f2436_state_r5_0_0_4_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_4_2]
  rfl
def f2436_state_r5_0_0_4_3 : CutState := ⟨14,[8720,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r5_0_0_4_3 : frontier 4 3 f2436_state_r5_0_0_4_3 = [] := by decide +kernel
theorem f2436_done_r5_0_0_4_3 : cutEval 4 f2436_state_r5_0_0_4_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_4_3]
  rfl
def f2436_state_r5_0_0_4_4 : CutState := ⟨14,[2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r5_0_0_4_4 : frontier 4 1 f2436_state_r5_0_0_4_4 = [] := by decide +kernel
theorem f2436_done_r5_0_0_4_4 : cutEval 4 f2436_state_r5_0_0_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_4_4]
  rfl
def f2436_state_r5_0_0_4 : CutState := ⟨15,[2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r5_0_0_4 : frontier 4 1 f2436_state_r5_0_0_4 = [f2436_state_r5_0_0_4_0, f2436_state_r5_0_0_4_1, f2436_state_r5_0_0_4_2, f2436_state_r5_0_0_4_3, f2436_state_r5_0_0_4_4] := by decide +kernel
theorem f2436_done_r5_0_0_4 : cutEval 4 f2436_state_r5_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_4]
  simp [f2436_done_r5_0_0_4_0, f2436_done_r5_0_0_4_1, f2436_done_r5_0_0_4_2, f2436_done_r5_0_0_4_3, f2436_done_r5_0_0_4_4]
def f2436_state_r5_0_0_5 : CutState := ⟨15,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r5_0_0_5 : frontier 4 1 f2436_state_r5_0_0_5 = [] := by decide +kernel
theorem f2436_done_r5_0_0_5 : cutEval 4 f2436_state_r5_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_5]
  rfl
def f2436_state_r5_0_0 : CutState := ⟨16,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r5_0_0 : frontier 4 1 f2436_state_r5_0_0 = [f2436_state_r5_0_0_0, f2436_state_r5_0_0_1, f2436_state_r5_0_0_2, f2436_state_r5_0_0_3, f2436_state_r5_0_0_4, f2436_state_r5_0_0_5] := by decide +kernel
theorem f2436_done_r5_0_0 : cutEval 4 f2436_state_r5_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0]
  simp [f2436_done_r5_0_0_0, f2436_done_r5_0_0_1, f2436_done_r5_0_0_2, f2436_done_r5_0_0_3, f2436_done_r5_0_0_4, f2436_done_r5_0_0_5]
end ShanDenseSearch
