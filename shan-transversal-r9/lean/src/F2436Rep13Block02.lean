import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_0_3_1_3 : CutState := ⟨13,[9232,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276]),(false,[]),(false,[324,2116,8260]),(false,[208,4176]),(false,[608])],1,11⟩
theorem f2436_children_r13_0_0_3_1_3 : frontier 4 1 f2436_state_r13_0_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r13_0_0_3_1_3 : cutEval 4 f2436_state_r13_0_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_3_1_3]
  rfl
def f2436_state_r13_0_0_3_1_4 : CutState := ⟨13,[9248,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[276,1044,8212]),(false,[2084]),(false,[324,2116,8260]),(false,[1104]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r13_0_0_3_1_4 : frontier 4 2 f2436_state_r13_0_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r13_0_0_3_1_4 : cutEval 4 f2436_state_r13_0_0_3_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_0_3_1_4]
  rfl
def f2436_state_r13_0_0_3_1_5 : CutState := ⟨13,[4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_0_0_3_1_5 : frontier 4 1 f2436_state_r13_0_0_3_1_5 = [] := by decide +kernel
theorem f2436_done_r13_0_0_3_1_5 : cutEval 4 f2436_state_r13_0_0_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_3_1_5]
  rfl
def f2436_state_r13_0_0_3_1 : CutState := ⟨14,[4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_0_0_3_1 : frontier 4 1 f2436_state_r13_0_0_3_1 = [f2436_state_r13_0_0_3_1_0, f2436_state_r13_0_0_3_1_1, f2436_state_r13_0_0_3_1_2, f2436_state_r13_0_0_3_1_3, f2436_state_r13_0_0_3_1_4, f2436_state_r13_0_0_3_1_5] := by decide +kernel
theorem f2436_done_r13_0_0_3_1 : cutEval 4 f2436_state_r13_0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_3_1]
  simp [f2436_done_r13_0_0_3_1_0, f2436_done_r13_0_0_3_1_1, f2436_done_r13_0_0_3_1_2, f2436_done_r13_0_0_3_1_3, f2436_done_r13_0_0_3_1_4, f2436_done_r13_0_0_3_1_5]
def f2436_state_r13_0_0_3_2 : CutState := ⟨14,[2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r13_0_0_3_2 : frontier 4 1 f2436_state_r13_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r13_0_0_3_2 : cutEval 4 f2436_state_r13_0_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_3_2]
  rfl
def f2436_state_r13_0_0_3 : CutState := ⟨15,[2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r13_0_0_3 : frontier 4 1 f2436_state_r13_0_0_3 = [f2436_state_r13_0_0_3_0, f2436_state_r13_0_0_3_1, f2436_state_r13_0_0_3_2] := by decide +kernel
theorem f2436_done_r13_0_0_3 : cutEval 4 f2436_state_r13_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_3]
  simp [f2436_done_r13_0_0_3_0, f2436_done_r13_0_0_3_1, f2436_done_r13_0_0_3_2]
def f2436_state_r13_0_0_4_0 : CutState := ⟨14,[4610,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6148,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,1058]),(false,[194,2114]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,1060]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r13_0_0_4_0 : frontier 4 1 f2436_state_r13_0_0_4_0 = [] := by decide +kernel
theorem f2436_done_r13_0_0_4_0 : cutEval 4 f2436_state_r13_0_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_4_0]
  rfl
def f2436_state_r13_0_0_4_1_0 : CutState := ⟨13,[9217,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r13_0_0_4_1_0 : frontier 4 3 f2436_state_r13_0_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_0_4_1_0 : cutEval 4 f2436_state_r13_0_0_4_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_0_4_1_0]
  rfl
end ShanDenseSearch
