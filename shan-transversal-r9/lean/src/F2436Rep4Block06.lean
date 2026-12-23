import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block05
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_0_1_3_2_1_3 : CutState := ⟨11,[4113,6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058]),(false,[530]),(false,[162,4130]),(false,[194,4162]),(false,[140]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,8260]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r4_0_0_1_3_2_1_3 : frontier 4 3 f2436_state_r4_0_0_1_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_3 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_2_1_3]
  rfl
def f2436_state_r4_0_0_1_3_2_1_4 : CutState := ⟨11,[8209,6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,2058]),(false,[530]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268]),(false,[1044]),(false,[164,1060]),(false,[196,8260]),(false,[592]),(false,[224])],0,10⟩
theorem f2436_children_r4_0_0_1_3_2_1_4 : frontier 4 3 f2436_state_r4_0_0_1_3_2_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_4 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_2_1_4]
  rfl
def f2436_state_r4_0_0_1_3_2_1_5 : CutState := ⟨11,[6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,2058]),(false,[530]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_3_2_1_5 : frontier 4 3 f2436_state_r4_0_0_1_3_2_1_5 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_5 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_2_1_5]
  rfl
def f2436_state_r4_0_0_1_3_2_1 : CutState := ⟨12,[6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_3_2_1 : frontier 4 1 f2436_state_r4_0_0_1_3_2_1 = [f2436_state_r4_0_0_1_3_2_1_0, f2436_state_r4_0_0_1_3_2_1_1, f2436_state_r4_0_0_1_3_2_1_2, f2436_state_r4_0_0_1_3_2_1_3, f2436_state_r4_0_0_1_3_2_1_4, f2436_state_r4_0_0_1_3_2_1_5] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1 : cutEval 4 f2436_state_r4_0_0_1_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_2_1]
  simp [f2436_done_r4_0_0_1_3_2_1_0, f2436_done_r4_0_0_1_3_2_1_1, f2436_done_r4_0_0_1_3_2_1_2, f2436_done_r4_0_0_1_3_2_1_3, f2436_done_r4_0_0_1_3_2_1_4, f2436_done_r4_0_0_1_3_2_1_5]
def f2436_state_r4_0_0_1_3_2_2 : CutState := ⟨12,[9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_3_2_2 : frontier 4 1 f2436_state_r4_0_0_1_3_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_2 : cutEval 4 f2436_state_r4_0_0_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_2_2]
  rfl
def f2436_state_r4_0_0_1_3_2 : CutState := ⟨13,[9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_3_2 : frontier 4 1 f2436_state_r4_0_0_1_3_2 = [f2436_state_r4_0_0_1_3_2_0, f2436_state_r4_0_0_1_3_2_1, f2436_state_r4_0_0_1_3_2_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2 : cutEval 4 f2436_state_r4_0_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_2]
  simp [f2436_done_r4_0_0_1_3_2_0, f2436_done_r4_0_0_1_3_2_1, f2436_done_r4_0_0_1_3_2_2]
def f2436_state_r4_0_0_1_3_3 : CutState := ⟨13,[9232,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[1058]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[292,1060]),(false,[324,2116,8260]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r4_0_0_1_3_3 : frontier 4 2 f2436_state_r4_0_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_3 : cutEval 4 f2436_state_r4_0_0_1_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_0_1_3_3]
  rfl
def f2436_state_r4_0_0_1_3_4 : CutState := ⟨13,[8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_0_0_1_3_4 : frontier 4 1 f2436_state_r4_0_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_4 : cutEval 4 f2436_state_r4_0_0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_4]
  rfl
end ShanDenseSearch
