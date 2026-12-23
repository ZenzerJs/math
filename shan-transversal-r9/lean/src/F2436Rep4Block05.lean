import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_0_1_3_0_1 : CutState := ⟨12,[6176,9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,1034,2058]),(false,[530]),(false,[162,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_3_0_1 : frontier 4 2 f2436_state_r4_0_0_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_1 : cutEval 4 f2436_state_r4_0_0_1_3_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_0_1_3_0_1]
  rfl
def f2436_state_r4_0_0_1_3_0_2 : CutState := ⟨12,[9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_0_1_3_0_2 : frontier 4 1 f2436_state_r4_0_0_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0_2 : cutEval 4 f2436_state_r4_0_0_1_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_0_2]
  rfl
def f2436_state_r4_0_0_1_3_0 : CutState := ⟨13,[9217,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_0_1_3_0 : frontier 4 1 f2436_state_r4_0_0_1_3_0 = [f2436_state_r4_0_0_1_3_0_0, f2436_state_r4_0_0_1_3_0_1, f2436_state_r4_0_0_1_3_0_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_0 : cutEval 4 f2436_state_r4_0_0_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_0]
  simp [f2436_done_r4_0_0_1_3_0_0, f2436_done_r4_0_0_1_3_0_1, f2436_done_r4_0_0_1_3_0_2]
def f2436_state_r4_0_0_1_3_1 : CutState := ⟨13,[9220,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042]),(false,[1058]),(false,[]),(false,[140,268,2060]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_0_1_3_1 : frontier 4 1 f2436_state_r4_0_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_1 : cutEval 4 f2436_state_r4_0_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_1]
  rfl
def f2436_state_r4_0_0_1_3_2_0 : CutState := ⟨12,[6146,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138]),(false,[530,1042]),(false,[162,1058]),(false,[194]),(false,[140,268,2060]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_3_2_0 : frontier 4 3 f2436_state_r4_0_0_1_3_2_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_0 : cutEval 4 f2436_state_r4_0_0_1_3_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_3_2_0]
  rfl
def f2436_state_r4_0_0_1_3_2_1_0 : CutState := ⟨11,[145,6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138]),(false,[530]),(false,[162,2082,4130]),(false,[194,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104]),(false,[224])],0,10⟩
theorem f2436_children_r4_0_0_1_3_2_1_0 : frontier 4 4 f2436_state_r4_0_0_1_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_0 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_0_1_3_2_1_0]
  rfl
def f2436_state_r4_0_0_1_3_2_1_1 : CutState := ⟨11,[529,6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058]),(false,[]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r4_0_0_1_3_2_1_1 : frontier 4 1 f2436_state_r4_0_0_1_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_1 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_3_2_1_1]
  rfl
def f2436_state_r4_0_0_1_3_2_1_2 : CutState := ⟨11,[1041,6148,9224,8736,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[2058]),(false,[530]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[8212]),(false,[292,1060]),(false,[324,8260]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r4_0_0_1_3_2_1_2 : frontier 4 2 f2436_state_r4_0_0_1_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_3_2_1_2 : cutEval 4 f2436_state_r4_0_0_1_3_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_0_1_3_2_1_2]
  rfl
end ShanDenseSearch
