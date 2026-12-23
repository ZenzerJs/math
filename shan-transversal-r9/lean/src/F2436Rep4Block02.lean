import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block00
import F2436Rep4Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_0_1_1 : CutState := ⟨14,[8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,1044,2068]),(false,[164,292,1060,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_0_0_1_1 : frontier 4 1 f2436_state_r4_0_0_1_1 = [f2436_state_r4_0_0_1_1_0, f2436_state_r4_0_0_1_1_1, f2436_state_r4_0_0_1_1_2, f2436_state_r4_0_0_1_1_3, f2436_state_r4_0_0_1_1_4] := by decide +kernel
theorem f2436_done_r4_0_0_1_1 : cutEval 4 f2436_state_r4_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_1]
  simp [f2436_done_r4_0_0_1_1_0, f2436_done_r4_0_0_1_1_1, f2436_done_r4_0_0_1_1_2, f2436_done_r4_0_0_1_1_3, f2436_done_r4_0_0_1_1_4]
def f2436_state_r4_0_0_1_2_0_0 : CutState := ⟨12,[6160,9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,1042]),(false,[546]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044]),(false,[]),(false,[196,324,8260]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r4_0_0_1_2_0_0 : frontier 4 3 f2436_state_r4_0_0_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_0 : cutEval 4 f2436_state_r4_0_0_1_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_0_0]
  rfl
def f2436_state_r4_0_0_1_2_0_1_0 : CutState := ⟨11,[145,6176,9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,1034,2058]),(false,[2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,2060,8204]),(false,[276,2068]),(false,[8228]),(false,[196,324,8260]),(false,[2128,4176]),(false,[608])],0,10⟩
theorem f2436_children_r4_0_0_1_2_0_1_0 : frontier 4 3 f2436_state_r4_0_0_1_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_1_0 : cutEval 4 f2436_state_r4_0_0_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_0_1_0]
  rfl
def f2436_state_r4_0_0_1_2_0_1_1 : CutState := ⟨11,[4113,6176,9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,1034,2058]),(false,[146,2066]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[276,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,2128]),(false,[1120])],0,10⟩
theorem f2436_children_r4_0_0_1_2_0_1_1 : frontier 4 4 f2436_state_r4_0_0_1_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_1_1 : cutEval 4 f2436_state_r4_0_0_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_0_1_2_0_1_1]
  rfl
def f2436_state_r4_0_0_1_2_0_1_2 : CutState := ⟨11,[6176,9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,1034,2058]),(false,[146,2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[276,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_2_0_1_2 : frontier 4 3 f2436_state_r4_0_0_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_1_2 : cutEval 4 f2436_state_r4_0_0_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_0_1_2]
  rfl
def f2436_state_r4_0_0_1_2_0_1 : CutState := ⟨12,[6176,9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,1034,2058]),(false,[146,2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[276,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_2_0_1 : frontier 4 1 f2436_state_r4_0_0_1_2_0_1 = [f2436_state_r4_0_0_1_2_0_1_0, f2436_state_r4_0_0_1_2_0_1_1, f2436_state_r4_0_0_1_2_0_1_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_1 : cutEval 4 f2436_state_r4_0_0_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_0_1]
  simp [f2436_done_r4_0_0_1_2_0_1_0, f2436_done_r4_0_0_1_2_0_1_1, f2436_done_r4_0_0_1_2_0_1_2]
def f2436_state_r4_0_0_1_2_0_2 : CutState := ⟨12,[9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_2_0_2 : frontier 4 1 f2436_state_r4_0_0_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0_2 : cutEval 4 f2436_state_r4_0_0_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_0_2]
  rfl
def f2436_state_r4_0_0_1_2_0 : CutState := ⟨13,[9217,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_2_0 : frontier 4 1 f2436_state_r4_0_0_1_2_0 = [f2436_state_r4_0_0_1_2_0_0, f2436_state_r4_0_0_1_2_0_1, f2436_state_r4_0_0_1_2_0_2] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_0 : cutEval 4 f2436_state_r4_0_0_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_0]
  simp [f2436_done_r4_0_0_1_2_0_0, f2436_done_r4_0_0_1_2_0_1, f2436_done_r4_0_0_1_2_0_2]
end ShanDenseSearch
