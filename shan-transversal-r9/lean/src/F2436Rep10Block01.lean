import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block00
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_0_1_1_2_1 : CutState := ⟨12,[10256,8736,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044]),(false,[292]),(false,[196,324,8260]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_0_1_1_2_1 : frontier 4 4 f2436_state_r10_0_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r10_0_0_1_1_2_1 : cutEval 4 f2436_state_r10_0_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_0_1_1_2_1]
  rfl
def f2436_state_r10_0_0_1_1_2_2 : CutState := ⟨12,[8736,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_0_0_1_1_2_2 : frontier 4 1 f2436_state_r10_0_0_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r10_0_0_1_1_2_2 : cutEval 4 f2436_state_r10_0_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1_1_2_2]
  rfl
def f2436_state_r10_0_0_1_1_2 : CutState := ⟨13,[8736,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_0_0_1_1_2 : frontier 4 1 f2436_state_r10_0_0_1_1_2 = [f2436_state_r10_0_0_1_1_2_0, f2436_state_r10_0_0_1_1_2_1, f2436_state_r10_0_0_1_1_2_2] := by decide +kernel
theorem f2436_done_r10_0_0_1_1_2 : cutEval 4 f2436_state_r10_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1_1_2]
  simp [f2436_done_r10_0_0_1_1_2_0, f2436_done_r10_0_0_1_1_2_1, f2436_done_r10_0_0_1_1_2_2]
def f2436_state_r10_0_0_1_1_3 : CutState := ⟨13,[4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r10_0_0_1_1_3 : frontier 4 1 f2436_state_r10_0_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r10_0_0_1_1_3 : cutEval 4 f2436_state_r10_0_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1_1_3]
  rfl
def f2436_state_r10_0_0_1_1 : CutState := ⟨14,[4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r10_0_0_1_1 : frontier 4 1 f2436_state_r10_0_0_1_1 = [f2436_state_r10_0_0_1_1_0, f2436_state_r10_0_0_1_1_1, f2436_state_r10_0_0_1_1_2, f2436_state_r10_0_0_1_1_3] := by decide +kernel
theorem f2436_done_r10_0_0_1_1 : cutEval 4 f2436_state_r10_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1_1]
  simp [f2436_done_r10_0_0_1_1_0, f2436_done_r10_0_0_1_1_1, f2436_done_r10_0_0_1_1_2, f2436_done_r10_0_0_1_1_3]
def f2436_state_r10_0_0_1_2 : CutState := ⟨14,[2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r10_0_0_1_2 : frontier 4 1 f2436_state_r10_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r10_0_0_1_2 : cutEval 4 f2436_state_r10_0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1_2]
  rfl
def f2436_state_r10_0_0_1 : CutState := ⟨15,[2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8712,8720,8736]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r10_0_0_1 : frontier 4 1 f2436_state_r10_0_0_1 = [f2436_state_r10_0_0_1_0, f2436_state_r10_0_0_1_1, f2436_state_r10_0_0_1_2] := by decide +kernel
theorem f2436_done_r10_0_0_1 : cutEval 4 f2436_state_r10_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_0_1]
  simp [f2436_done_r10_0_0_1_0, f2436_done_r10_0_0_1_1, f2436_done_r10_0_0_1_2]
def f2436_state_r10_0_0_2 : CutState := ⟨15,[2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610]),(true,[8705,8708,8720,8736]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r10_0_0_2 : frontier 4 3 f2436_state_r10_0_0_2 = [] := by decide +kernel
theorem f2436_done_r10_0_0_2 : cutEval 4 f2436_state_r10_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_0_0_2]
  rfl
end ShanDenseSearch
