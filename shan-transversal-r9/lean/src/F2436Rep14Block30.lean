import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_3_2_1_0 : CutState := ⟨12,[10244,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[]),(false,[]),(false,[1104,8272]),(false,[224,352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_1_0 : frontier 4 1 f2436_state_r14_0_2_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_0 : cutEval 4 f2436_state_r14_0_2_3_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_1_0]
  rfl
def f2436_state_r14_0_2_3_2_1_1_0 : CutState := ⟨11,[145,10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[4129,8225]),(false,[138,1034,2058,4106]),(false,[1042,4114]),(false,[]),(false,[]),(false,[140,1036]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[352,8288])],0,10⟩
theorem f2436_children_r14_0_2_3_2_1_1_0 : frontier 4 1 f2436_state_r14_0_2_3_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1_0 : cutEval 4 f2436_state_r14_0_2_3_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_1_1_0]
  rfl
def f2436_state_r14_0_2_3_2_1_1_1 : CutState := ⟨11,[529,10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,4114]),(false,[2082]),(false,[2114]),(false,[140,1036,2060]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[352,2144,8288])],0,10⟩
theorem f2436_children_r14_0_2_3_2_1_1_1 : frontier 4 4 f2436_state_r14_0_2_3_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1_1 : cutEval 4 f2436_state_r14_0_2_3_2_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_3_2_1_1_1]
  rfl
def f2436_state_r14_0_2_3_2_1_1_2 : CutState := ⟨11,[1041,10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,4114]),(false,[]),(false,[4162]),(false,[140,1036,2060]),(false,[]),(false,[8228]),(false,[8260]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r14_0_2_3_2_1_1_2 : frontier 4 1 f2436_state_r14_0_2_3_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1_2 : cutEval 4 f2436_state_r14_0_2_3_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_1_1_2]
  rfl
def f2436_state_r14_0_2_3_2_1_1_3 : CutState := ⟨11,[4113,10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,1034,2058,4106]),(false,[146,1042]),(false,[2082]),(false,[4162]),(false,[140,1036,2060]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[2144,8288])],0,10⟩
theorem f2436_children_r14_0_2_3_2_1_1_3 : frontier 4 3 f2436_state_r14_0_2_3_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1_3 : cutEval 4 f2436_state_r14_0_2_3_2_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_3_2_1_1_3]
  rfl
def f2436_state_r14_0_2_3_2_1_1_4 : CutState := ⟨11,[10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_1_1_4 : frontier 4 3 f2436_state_r14_0_2_3_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1_4 : cutEval 4 f2436_state_r14_0_2_3_2_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_3_2_1_1_4]
  rfl
def f2436_state_r14_0_2_3_2_1_1 : CutState := ⟨12,[10256,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[1104]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_1_1 : frontier 4 1 f2436_state_r14_0_2_3_2_1_1 = [f2436_state_r14_0_2_3_2_1_1_0, f2436_state_r14_0_2_3_2_1_1_1, f2436_state_r14_0_2_3_2_1_1_2, f2436_state_r14_0_2_3_2_1_1_3, f2436_state_r14_0_2_3_2_1_1_4] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_1 : cutEval 4 f2436_state_r14_0_2_3_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_1_1]
  simp [f2436_done_r14_0_2_3_2_1_1_0, f2436_done_r14_0_2_3_2_1_1_1, f2436_done_r14_0_2_3_2_1_1_2, f2436_done_r14_0_2_3_2_1_1_3, f2436_done_r14_0_2_3_2_1_1_4]
def f2436_state_r14_0_2_3_2_1_2 : CutState := ⟨12,[10272,8706,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058,4106]),(false,[]),(false,[162,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[]),(false,[8260]),(false,[8272]),(false,[224,352])],0,11⟩
theorem f2436_children_r14_0_2_3_2_1_2 : frontier 4 1 f2436_state_r14_0_2_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_1_2 : cutEval 4 f2436_state_r14_0_2_3_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_1_2]
  rfl
end ShanDenseSearch
