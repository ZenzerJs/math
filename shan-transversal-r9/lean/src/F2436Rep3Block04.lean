import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_0_1_3_1_1_4 : CutState := ⟨11,[10256,6148,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082]),(false,[194,2114,4162]),(false,[140,268,1036,8204]),(false,[1044]),(false,[292]),(false,[196,324,8260]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_0_1_3_1_1_4 : frontier 4 3 f2436_state_r3_0_0_1_3_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_1_1_4 : cutEval 4 f2436_state_r3_0_0_1_3_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_0_1_3_1_1_4]
  rfl
def f2436_state_r3_0_0_1_3_1_1 : CutState := ⟨12,[10256,6148,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082]),(false,[194,2114,4162]),(false,[140,268,1036,8204]),(false,[1044]),(false,[292]),(false,[196,324,8260]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_0_1_3_1_1 : frontier 4 1 f2436_state_r3_0_0_1_3_1_1 = [f2436_state_r3_0_0_1_3_1_1_0, f2436_state_r3_0_0_1_3_1_1_1, f2436_state_r3_0_0_1_3_1_1_2, f2436_state_r3_0_0_1_3_1_1_3, f2436_state_r3_0_0_1_3_1_1_4] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_1_1 : cutEval 4 f2436_state_r3_0_0_1_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_3_1_1]
  simp [f2436_done_r3_0_0_1_3_1_1_0, f2436_done_r3_0_0_1_3_1_1_1, f2436_done_r3_0_0_1_3_1_1_2, f2436_done_r3_0_0_1_3_1_1_3, f2436_done_r3_0_0_1_3_1_1_4]
def f2436_state_r3_0_0_1_3_1_2 : CutState := ⟨12,[6148,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_3_1_2 : frontier 4 1 f2436_state_r3_0_0_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_1_2 : cutEval 4 f2436_state_r3_0_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_3_1_2]
  rfl
def f2436_state_r3_0_0_1_3_1 : CutState := ⟨13,[6148,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_3_1 : frontier 4 1 f2436_state_r3_0_0_1_3_1 = [f2436_state_r3_0_0_1_3_1_0, f2436_state_r3_0_0_1_3_1_1, f2436_state_r3_0_0_1_3_1_2] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_1 : cutEval 4 f2436_state_r3_0_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_3_1]
  simp [f2436_done_r3_0_0_1_3_1_0, f2436_done_r3_0_0_1_3_1_1, f2436_done_r3_0_0_1_3_1_2]
def f2436_state_r3_0_0_1_3_2 : CutState := ⟨13,[6160,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[292,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_3_2 : frontier 4 5 f2436_state_r3_0_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_2 : cutEval 4 f2436_state_r3_0_0_1_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_0_1_3_2]
  rfl
def f2436_state_r3_0_0_1_3_3 : CutState := ⟨13,[6176,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,1034,2058]),(false,[530]),(false,[162,1058]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,1060]),(false,[196,324,2116,8260]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_0_1_3_3 : frontier 4 2 f2436_state_r3_0_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_3 : cutEval 4 f2436_state_r3_0_0_1_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_0_1_3_3]
  rfl
def f2436_state_r3_0_0_1_3_4 : CutState := ⟨13,[8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_0_1_3_4 : frontier 4 1 f2436_state_r3_0_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_3_4 : cutEval 4 f2436_state_r3_0_0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_3_4]
  rfl
def f2436_state_r3_0_0_1_3 : CutState := ⟨14,[8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_0_1_3 : frontier 4 1 f2436_state_r3_0_0_1_3 = [f2436_state_r3_0_0_1_3_0, f2436_state_r3_0_0_1_3_1, f2436_state_r3_0_0_1_3_2, f2436_state_r3_0_0_1_3_3, f2436_state_r3_0_0_1_3_4] := by decide +kernel
theorem f2436_done_r3_0_0_1_3 : cutEval 4 f2436_state_r3_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_3]
  simp [f2436_done_r3_0_0_1_3_0, f2436_done_r3_0_0_1_3_1, f2436_done_r3_0_0_1_3_2, f2436_done_r3_0_0_1_3_3, f2436_done_r3_0_0_1_3_4]
end ShanDenseSearch
