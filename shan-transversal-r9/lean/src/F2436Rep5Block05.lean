import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block02
import F2436Rep5Block03
import F2436Rep5Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_0_1_4 : CutState := ⟨14,[2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r5_0_0_1_4 : frontier 4 1 f2436_state_r5_0_0_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_0_1_4 : cutEval 4 f2436_state_r5_0_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_1_4]
  rfl
def f2436_state_r5_0_0_1 : CutState := ⟨15,[2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r5_0_0_1 : frontier 4 1 f2436_state_r5_0_0_1 = [f2436_state_r5_0_0_1_0, f2436_state_r5_0_0_1_1, f2436_state_r5_0_0_1_2, f2436_state_r5_0_0_1_3, f2436_state_r5_0_0_1_4] := by decide +kernel
theorem f2436_done_r5_0_0_1 : cutEval 4 f2436_state_r5_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_1]
  simp [f2436_done_r5_0_0_1_0, f2436_done_r5_0_0_1_1, f2436_done_r5_0_0_1_2, f2436_done_r5_0_0_1_3, f2436_done_r5_0_0_1_4]
def f2436_state_r5_0_0_2_0 : CutState := ⟨14,[8705,2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_2_0 : frontier 4 5 f2436_state_r5_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r5_0_0_2_0 : cutEval 4 f2436_state_r5_0_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_0_2_0]
  rfl
def f2436_state_r5_0_0_2_1 : CutState := ⟨14,[8708,2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[530,1042]),(false,[546,1058]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,292,1060,2084]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_2_1 : frontier 4 3 f2436_state_r5_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r5_0_0_2_1 : cutEval 4 f2436_state_r5_0_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_2_1]
  rfl
def f2436_state_r5_0_0_2_2 : CutState := ⟨14,[8720,2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r5_0_0_2_2 : frontier 4 3 f2436_state_r5_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r5_0_0_2_2 : cutEval 4 f2436_state_r5_0_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_2_2]
  rfl
def f2436_state_r5_0_0_2_3 : CutState := ⟨14,[8736,2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r5_0_0_2_3 : frontier 4 3 f2436_state_r5_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r5_0_0_2_3 : cutEval 4 f2436_state_r5_0_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_0_2_3]
  rfl
def f2436_state_r5_0_0_2_4 : CutState := ⟨14,[2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_0_0_2_4 : frontier 4 1 f2436_state_r5_0_0_2_4 = [] := by decide +kernel
theorem f2436_done_r5_0_0_2_4 : cutEval 4 f2436_state_r5_0_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_2_4]
  rfl
def f2436_state_r5_0_0_2 : CutState := ⟨15,[2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_0_0_2 : frontier 4 1 f2436_state_r5_0_0_2 = [f2436_state_r5_0_0_2_0, f2436_state_r5_0_0_2_1, f2436_state_r5_0_0_2_2, f2436_state_r5_0_0_2_3, f2436_state_r5_0_0_2_4] := by decide +kernel
theorem f2436_done_r5_0_0_2 : cutEval 4 f2436_state_r5_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_0_2]
  simp [f2436_done_r5_0_0_2_0, f2436_done_r5_0_0_2_1, f2436_done_r5_0_0_2_2, f2436_done_r5_0_0_2_3, f2436_done_r5_0_0_2_4]
end ShanDenseSearch
