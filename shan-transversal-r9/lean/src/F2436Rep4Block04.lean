import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block02
import F2436Rep4Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_0_1_2_2 : CutState := ⟨13,[9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_2_2 : frontier 4 1 f2436_state_r4_0_0_1_2_2 = [f2436_state_r4_0_0_1_2_2_0, f2436_state_r4_0_0_1_2_2_1, f2436_state_r4_0_0_1_2_2_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2 : cutEval 4 f2436_state_r4_0_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_2]
  simp [f2436_done_r4_0_0_1_2_2_0, f2436_done_r4_0_0_1_2_2_1, f2436_done_r4_0_0_1_2_2_2]
def f2436_state_r4_0_0_1_2_3 : CutState := ⟨13,[9248,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[276,1044]),(false,[]),(false,[324,2116,8260]),(false,[1104]),(false,[608])],1,11⟩
theorem f2436_children_r4_0_0_1_2_3 : frontier 4 2 f2436_state_r4_0_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_3 : cutEval 4 f2436_state_r4_0_0_1_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_0_1_2_3]
  rfl
def f2436_state_r4_0_0_1_2_4 : CutState := ⟨13,[8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_0_0_1_2_4 : frontier 4 1 f2436_state_r4_0_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_4 : cutEval 4 f2436_state_r4_0_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_4]
  rfl
def f2436_state_r4_0_0_1_2 : CutState := ⟨14,[8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_0_0_1_2 : frontier 4 1 f2436_state_r4_0_0_1_2 = [f2436_state_r4_0_0_1_2_0, f2436_state_r4_0_0_1_2_1, f2436_state_r4_0_0_1_2_2, f2436_state_r4_0_0_1_2_3, f2436_state_r4_0_0_1_2_4] := by decide +kernel
theorem f2436_done_r4_0_0_1_2 : cutEval 4 f2436_state_r4_0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2]
  simp [f2436_done_r4_0_0_1_2_0, f2436_done_r4_0_0_1_2_1, f2436_done_r4_0_0_1_2_2, f2436_done_r4_0_0_1_2_3, f2436_done_r4_0_0_1_2_4]
def f2436_state_r4_0_0_1_3_0_0_0 : CutState := ⟨11,[145,6160,9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[4129]),(false,[138,1034]),(false,[530,1042]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[292]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,4192])],0,10⟩
theorem f2436_children_r4_0_0_1_3_0_0_0 : frontier 4 4 f2436_state_r4_0_0_1_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_0_0 : cutEval 4 f2436_state_r4_0_0_1_3_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_0_1_3_0_0_0]
  rfl
def f2436_state_r4_0_0_1_3_0_0_1 : CutState := ⟨11,[529,6160,9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,1034,2058]),(false,[1042]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[292,2084]),(false,[196,324,8260]),(false,[1104]),(false,[224,2144])],0,10⟩
theorem f2436_children_r4_0_0_1_3_0_0_1 : frontier 4 3 f2436_state_r4_0_0_1_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_0_1 : cutEval 4 f2436_state_r4_0_0_1_3_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_0_0_1]
  rfl
def f2436_state_r4_0_0_1_3_0_0_2 : CutState := ⟨11,[6160,9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[292,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,2144,4192])],0,11⟩
theorem f2436_children_r4_0_0_1_3_0_0_2 : frontier 4 3 f2436_state_r4_0_0_1_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_0_2 : cutEval 4 f2436_state_r4_0_0_1_3_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_0_0_2]
  rfl
def f2436_state_r4_0_0_1_3_0_0 : CutState := ⟨12,[6160,9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[292,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,2144,4192])],0,11⟩
theorem f2436_children_r4_0_0_1_3_0_0 : frontier 4 1 f2436_state_r4_0_0_1_3_0_0 = [f2436_state_r4_0_0_1_3_0_0_0, f2436_state_r4_0_0_1_3_0_0_1, f2436_state_r4_0_0_1_3_0_0_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_0 : cutEval 4 f2436_state_r4_0_0_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_0_0]
  simp [f2436_done_r4_0_0_1_3_0_0_0, f2436_done_r4_0_0_1_3_0_0_1, f2436_done_r4_0_0_1_3_0_0_2]
end ShanDenseSearch
