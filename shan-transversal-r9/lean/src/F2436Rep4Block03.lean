import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_0_1_2_1 : CutState := ⟨13,[9220,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042]),(false,[546,1058]),(false,[]),(false,[140,268,2060]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116]),(false,[1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_2_1 : frontier 4 1 f2436_state_r4_0_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_1 : cutEval 4 f2436_state_r4_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_1]
  rfl
def f2436_state_r4_0_0_1_2_2_0 : CutState := ⟨12,[6146,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138]),(false,[146,1042]),(false,[546,1058]),(false,[194]),(false,[140,268,2060]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_2_2_0 : frontier 4 3 f2436_state_r4_0_0_1_2_2_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_0 : cutEval 4 f2436_state_r4_0_0_1_2_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_2_0]
  rfl
def f2436_state_r4_0_0_1_2_2_1_0 : CutState := ⟨11,[145,6148,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,2058]),(false,[2066,4114]),(false,[]),(false,[194,2114,4162]),(false,[140,268]),(false,[276,1044]),(false,[8228]),(false,[196,324,8260]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r4_0_0_1_2_2_1_0 : frontier 4 1 f2436_state_r4_0_0_1_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_1_0 : cutEval 4 f2436_state_r4_0_0_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_2_1_0]
  rfl
def f2436_state_r4_0_0_1_2_2_1_1 : CutState := ⟨11,[1041,6148,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,2058]),(false,[146,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,268]),(false,[148,276]),(false,[1060,8228]),(false,[324,8260]),(false,[208]),(false,[])],0,10⟩
theorem f2436_children_r4_0_0_1_2_2_1_1 : frontier 4 3 f2436_state_r4_0_0_1_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_1_1 : cutEval 4 f2436_state_r4_0_0_1_2_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_2_1_1]
  rfl
def f2436_state_r4_0_0_1_2_2_1_2 : CutState := ⟨11,[4113,6148,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,2058]),(false,[146,2066]),(false,[546]),(false,[194,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[1120])],0,10⟩
theorem f2436_children_r4_0_0_1_2_2_1_2 : frontier 4 4 f2436_state_r4_0_0_1_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_1_2 : cutEval 4 f2436_state_r4_0_0_1_2_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_0_1_2_2_1_2]
  rfl
def f2436_state_r4_0_0_1_2_2_1_3 : CutState := ⟨11,[6148,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_2_2_1_3 : frontier 4 3 f2436_state_r4_0_0_1_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_1_3 : cutEval 4 f2436_state_r4_0_0_1_2_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_0_1_2_2_1_3]
  rfl
def f2436_state_r4_0_0_1_2_2_1 : CutState := ⟨12,[6148,9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[1060,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_0_1_2_2_1 : frontier 4 1 f2436_state_r4_0_0_1_2_2_1 = [f2436_state_r4_0_0_1_2_2_1_0, f2436_state_r4_0_0_1_2_2_1_1, f2436_state_r4_0_0_1_2_2_1_2, f2436_state_r4_0_0_1_2_2_1_3] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_1 : cutEval 4 f2436_state_r4_0_0_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_2_1]
  simp [f2436_done_r4_0_0_1_2_2_1_0, f2436_done_r4_0_0_1_2_2_1_1, f2436_done_r4_0_0_1_2_2_1_2, f2436_done_r4_0_0_1_2_2_1_3]
def f2436_state_r4_0_0_1_2_2_2 : CutState := ⟨12,[9224,8720,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_0_1_2_2_2 : frontier 4 1 f2436_state_r4_0_0_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_0_1_2_2_2 : cutEval 4 f2436_state_r4_0_0_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_0_1_2_2_2]
  rfl
end ShanDenseSearch
