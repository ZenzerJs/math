import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_4_1_2_0_1 : CutState := ⟨11,[529,10256,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[352,8288])],0,10⟩
theorem f2436_children_r8_0_1_4_1_2_0_1 : frontier 4 4 f2436_state_r8_0_1_4_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_0_1 : cutEval 4 f2436_state_r8_0_1_4_1_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_4_1_2_0_1]
  rfl
def f2436_state_r8_0_1_4_1_2_0_2 : CutState := ⟨11,[1041,10256,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,2058,4106]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[]),(false,[8228]),(false,[8260]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_1_4_1_2_0_2 : frontier 4 2 f2436_state_r8_0_1_4_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_0_2 : cutEval 4 f2436_state_r8_0_1_4_1_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_1_4_1_2_0_2]
  rfl
def f2436_state_r8_0_1_4_1_2_0_3 : CutState := ⟨11,[4113,10256,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[]),(false,[]),(false,[4162]),(false,[140,4108]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[592,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_1_4_1_2_0_3 : frontier 4 1 f2436_state_r8_0_1_4_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_0_3 : cutEval 4 f2436_state_r8_0_1_4_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_2_0_3]
  rfl
def f2436_state_r8_0_1_4_1_2_0_4 : CutState := ⟨11,[10256,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_0_1_4_1_2_0_4 : frontier 4 3 f2436_state_r8_0_1_4_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_0_4 : cutEval 4 f2436_state_r8_0_1_4_1_2_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_4_1_2_0_4]
  rfl
def f2436_state_r8_0_1_4_1_2_0 : CutState := ⟨12,[10256,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_0_1_4_1_2_0 : frontier 4 1 f2436_state_r8_0_1_4_1_2_0 = [f2436_state_r8_0_1_4_1_2_0_0, f2436_state_r8_0_1_4_1_2_0_1, f2436_state_r8_0_1_4_1_2_0_2, f2436_state_r8_0_1_4_1_2_0_3, f2436_state_r8_0_1_4_1_2_0_4] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_0 : cutEval 4 f2436_state_r8_0_1_4_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_2_0]
  simp [f2436_done_r8_0_1_4_1_2_0_0, f2436_done_r8_0_1_4_1_2_0_1, f2436_done_r8_0_1_4_1_2_0_2, f2436_done_r8_0_1_4_1_2_0_3, f2436_done_r8_0_1_4_1_2_0_4]
def f2436_state_r8_0_1_4_1_2_1 : CutState := ⟨12,[10272,9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,2058,4106]),(false,[2066]),(false,[]),(false,[2114,4162]),(false,[140,268,4108]),(false,[]),(false,[1060]),(false,[8260]),(false,[]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r8_0_1_4_1_2_1 : frontier 4 1 f2436_state_r8_0_1_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_1 : cutEval 4 f2436_state_r8_0_1_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_2_1]
  rfl
def f2436_state_r8_0_1_4_1_2_2 : CutState := ⟨12,[9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_1_2_2 : frontier 4 1 f2436_state_r8_0_1_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2_2 : cutEval 4 f2436_state_r8_0_1_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_2_2]
  rfl
def f2436_state_r8_0_1_4_1_2 : CutState := ⟨13,[9224,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_1_2 : frontier 4 1 f2436_state_r8_0_1_4_1_2 = [f2436_state_r8_0_1_4_1_2_0, f2436_state_r8_0_1_4_1_2_1, f2436_state_r8_0_1_4_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_2 : cutEval 4 f2436_state_r8_0_1_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_2]
  simp [f2436_done_r8_0_1_4_1_2_0, f2436_done_r8_0_1_4_1_2_1, f2436_done_r8_0_1_4_1_2_2]
end ShanDenseSearch
