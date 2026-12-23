import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_4_1_2_1_0 : CutState := ⟨11,[145,6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[]),(false,[194,2114]),(false,[140,268,524]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592]),(false,[224,8288])],0,10⟩
theorem f2436_children_r7_0_3_4_1_2_1_0 : frontier 4 1 f2436_state_r7_0_3_4_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1_0 : cutEval 4 f2436_state_r7_0_3_4_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_1_2_1_0]
  rfl
def f2436_state_r7_0_3_4_1_2_1_1 : CutState := ⟨11,[529,6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[]),(false,[2114,4162]),(false,[140,268,524]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r7_0_3_4_1_2_1_1 : frontier 4 1 f2436_state_r7_0_3_4_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1_1 : cutEval 4 f2436_state_r7_0_3_4_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_1_2_1_1]
  rfl
def f2436_state_r7_0_3_4_1_2_1_2 : CutState := ⟨11,[1041,6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,524]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r7_0_3_4_1_2_1_2 : frontier 4 3 f2436_state_r7_0_3_4_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1_2 : cutEval 4 f2436_state_r7_0_3_4_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_3_4_1_2_1_2]
  rfl
def f2436_state_r7_0_3_4_1_2_1_3 : CutState := ⟨11,[4113,6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[290]),(false,[4162]),(false,[140,524]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[224,1120,8288])],0,10⟩
theorem f2436_children_r7_0_3_4_1_2_1_3 : frontier 4 4 f2436_state_r7_0_3_4_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1_3 : cutEval 4 f2436_state_r7_0_3_4_1_2_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_1_2_1_3]
  rfl
def f2436_state_r7_0_3_4_1_2_1_4 : CutState := ⟨11,[6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[290]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_0_3_4_1_2_1_4 : frontier 4 3 f2436_state_r7_0_3_4_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1_4 : cutEval 4 f2436_state_r7_0_3_4_1_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_3_4_1_2_1_4]
  rfl
def f2436_state_r7_0_3_4_1_2_1 : CutState := ⟨12,[6148,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[290]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_0_3_4_1_2_1 : frontier 4 1 f2436_state_r7_0_3_4_1_2_1 = [f2436_state_r7_0_3_4_1_2_1_0, f2436_state_r7_0_3_4_1_2_1_1, f2436_state_r7_0_3_4_1_2_1_2, f2436_state_r7_0_3_4_1_2_1_3, f2436_state_r7_0_3_4_1_2_1_4] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_1 : cutEval 4 f2436_state_r7_0_3_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_1_2_1]
  simp [f2436_done_r7_0_3_4_1_2_1_0, f2436_done_r7_0_3_4_1_2_1_1, f2436_done_r7_0_3_4_1_2_1_2, f2436_done_r7_0_3_4_1_2_1_3, f2436_done_r7_0_3_4_1_2_1_4]
def f2436_state_r7_0_3_4_1_2_2 : CutState := ⟨12,[6152,9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r7_0_3_4_1_2_2 : frontier 4 2 f2436_state_r7_0_3_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_2 : cutEval 4 f2436_state_r7_0_3_4_1_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_3_4_1_2_2]
  rfl
def f2436_state_r7_0_3_4_1_2_3 : CutState := ⟨12,[9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_1_2_3 : frontier 4 1 f2436_state_r7_0_3_4_1_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_1_2_3 : cutEval 4 f2436_state_r7_0_3_4_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_1_2_3]
  rfl
end ShanDenseSearch
