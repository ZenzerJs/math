import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_0_3_0 : CutState := ⟨14,[9217,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_3_0 : frontier 4 1 f2436_state_r0_0_0_3_0 = [f2436_state_r0_0_0_3_0_0, f2436_state_r0_0_0_3_0_1, f2436_state_r0_0_0_3_0_2, f2436_state_r0_0_0_3_0_3] := by decide +kernel
theorem f2436_done_r0_0_0_3_0 : cutEval 4 f2436_state_r0_0_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_3_0]
  simp [f2436_done_r0_0_0_3_0_0, f2436_done_r0_0_0_3_0_1, f2436_done_r0_0_0_3_0_2, f2436_done_r0_0_0_3_0_3]
def f2436_state_r0_0_0_3_1 : CutState := ⟨14,[9220,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042]),(false,[546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_3_1 : frontier 4 1 f2436_state_r0_0_0_3_1 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_1 : cutEval 4 f2436_state_r0_0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_3_1]
  rfl
def f2436_state_r0_0_0_3_2_0 : CutState := ⟨13,[6146,9224,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522]),(false,[146,1042]),(false,[546,1058]),(false,[194]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_3_2_0 : frontier 4 2 f2436_state_r0_0_0_3_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_2_0 : cutEval 4 f2436_state_r0_0_0_3_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_0_3_2_0]
  rfl
def f2436_state_r0_0_0_3_2_1 : CutState := ⟨13,[6148,9224,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[146,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_3_2_1 : frontier 4 5 f2436_state_r0_0_0_3_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_2_1 : cutEval 4 f2436_state_r0_0_0_3_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_0_3_2_1]
  rfl
def f2436_state_r0_0_0_3_2_2 : CutState := ⟨13,[6152,9224,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r0_0_0_3_2_2 : frontier 4 2 f2436_state_r0_0_0_3_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_2_2 : cutEval 4 f2436_state_r0_0_0_3_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_0_3_2_2]
  rfl
def f2436_state_r0_0_0_3_2_3 : CutState := ⟨13,[9224,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_3_2_3 : frontier 4 1 f2436_state_r0_0_0_3_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_2_3 : cutEval 4 f2436_state_r0_0_0_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_3_2_3]
  rfl
def f2436_state_r0_0_0_3_2 : CutState := ⟨14,[9224,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_3_2 : frontier 4 1 f2436_state_r0_0_0_3_2 = [f2436_state_r0_0_0_3_2_0, f2436_state_r0_0_0_3_2_1, f2436_state_r0_0_0_3_2_2, f2436_state_r0_0_0_3_2_3] := by decide +kernel
theorem f2436_done_r0_0_0_3_2 : cutEval 4 f2436_state_r0_0_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_3_2]
  simp [f2436_done_r0_0_0_3_2_0, f2436_done_r0_0_0_3_2_1, f2436_done_r0_0_0_3_2_2, f2436_done_r0_0_0_3_2_3]
def f2436_state_r0_0_0_3_3 : CutState := ⟨14,[9248,8720,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044]),(false,[]),(false,[196,324,2116,8260]),(false,[208,336,1104]),(false,[608])],2,11⟩
theorem f2436_children_r0_0_0_3_3 : frontier 4 3 f2436_state_r0_0_0_3_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_3_3 : cutEval 4 f2436_state_r0_0_0_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_0_3_3]
  rfl
end ShanDenseSearch
