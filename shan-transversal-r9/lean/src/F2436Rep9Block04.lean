import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_0_1_1_3_1 : CutState := ⟨12,[10272,9232,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276]),(false,[292,1060]),(false,[324,8260]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r9_0_0_1_1_3_1 : frontier 4 4 f2436_state_r9_0_0_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_3_1 : cutEval 4 f2436_state_r9_0_0_1_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_0_1_1_3_1]
  rfl
def f2436_state_r9_0_0_1_1_3_2 : CutState := ⟨12,[9232,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276]),(false,[292,1060,8228]),(false,[324,8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_0_0_1_1_3_2 : frontier 4 1 f2436_state_r9_0_0_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_3_2 : cutEval 4 f2436_state_r9_0_0_1_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_3_2]
  rfl
def f2436_state_r9_0_0_1_1_3 : CutState := ⟨13,[9232,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276]),(false,[292,1060,8228]),(false,[324,8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_0_0_1_1_3 : frontier 4 1 f2436_state_r9_0_0_1_1_3 = [f2436_state_r9_0_0_1_1_3_0, f2436_state_r9_0_0_1_1_3_1, f2436_state_r9_0_0_1_1_3_2] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_3 : cutEval 4 f2436_state_r9_0_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_3]
  simp [f2436_done_r9_0_0_1_1_3_0, f2436_done_r9_0_0_1_1_3_1, f2436_done_r9_0_0_1_1_3_2]
def f2436_state_r9_0_0_1_1_4_0 : CutState := ⟨12,[10248,9248,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034]),(false,[530]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036]),(false,[276,1044,8212]),(false,[164,292]),(false,[324,8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_0_1_1_4_0 : frontier 4 4 f2436_state_r9_0_0_1_1_4_0 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_4_0 : cutEval 4 f2436_state_r9_0_0_1_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_0_1_1_4_0]
  rfl
def f2436_state_r9_0_0_1_1_4_1 : CutState := ⟨12,[10256,9248,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276,1044]),(false,[292]),(false,[324,8260]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_0_1_1_4_1 : frontier 4 4 f2436_state_r9_0_0_1_1_4_1 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_4_1 : cutEval 4 f2436_state_r9_0_0_1_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_0_1_1_4_1]
  rfl
def f2436_state_r9_0_0_1_1_4_2 : CutState := ⟨12,[9248,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292]),(false,[324,8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_0_1_1_4_2 : frontier 4 1 f2436_state_r9_0_0_1_1_4_2 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_4_2 : cutEval 4 f2436_state_r9_0_0_1_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_4_2]
  rfl
def f2436_state_r9_0_0_1_1_4 : CutState := ⟨13,[9248,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292]),(false,[324,8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_0_1_1_4 : frontier 4 1 f2436_state_r9_0_0_1_1_4 = [f2436_state_r9_0_0_1_1_4_0, f2436_state_r9_0_0_1_1_4_1, f2436_state_r9_0_0_1_1_4_2] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_4 : cutEval 4 f2436_state_r9_0_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_4]
  simp [f2436_done_r9_0_0_1_1_4_0, f2436_done_r9_0_0_1_1_4_1, f2436_done_r9_0_0_1_1_4_2]
def f2436_state_r9_0_0_1_1_5 : CutState := ⟨13,[4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_0_0_1_1_5 : frontier 4 1 f2436_state_r9_0_0_1_1_5 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_5 : cutEval 4 f2436_state_r9_0_0_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_5]
  rfl
end ShanDenseSearch
