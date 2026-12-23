import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block17
import F2436Rep14Block18
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_2_1_2 : CutState := ⟨12,[10272,8706,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,2058,4106]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_2_1_2 : frontier 4 1 f2436_state_r14_0_2_1_2_1_2 = [f2436_state_r14_0_2_1_2_1_2_0, f2436_state_r14_0_2_1_2_1_2_1, f2436_state_r14_0_2_1_2_1_2_2, f2436_state_r14_0_2_1_2_1_2_3, f2436_state_r14_0_2_1_2_1_2_4, f2436_state_r14_0_2_1_2_1_2_5] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_1_2 : cutEval 4 f2436_state_r14_0_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_1_2]
  simp [f2436_done_r14_0_2_1_2_1_2_0, f2436_done_r14_0_2_1_2_1_2_1, f2436_done_r14_0_2_1_2_1_2_2, f2436_done_r14_0_2_1_2_1_2_3, f2436_done_r14_0_2_1_2_1_2_4, f2436_done_r14_0_2_1_2_1_2_5]
def f2436_state_r14_0_2_1_2_1_3 : CutState := ⟨12,[8706,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_1_2_1_3 : frontier 4 1 f2436_state_r14_0_2_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_1_3 : cutEval 4 f2436_state_r14_0_2_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_1_3]
  rfl
def f2436_state_r14_0_2_1_2_1 : CutState := ⟨13,[8706,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_1_2_1 : frontier 4 1 f2436_state_r14_0_2_1_2_1 = [f2436_state_r14_0_2_1_2_1_0, f2436_state_r14_0_2_1_2_1_1, f2436_state_r14_0_2_1_2_1_2, f2436_state_r14_0_2_1_2_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_1 : cutEval 4 f2436_state_r14_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_1]
  simp [f2436_done_r14_0_2_1_2_1_0, f2436_done_r14_0_2_1_2_1_1, f2436_done_r14_0_2_1_2_1_2, f2436_done_r14_0_2_1_2_1_3]
def f2436_state_r14_0_2_1_2_2_0_0 : CutState := ⟨11,[145,10242,8720,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,4106]),(false,[1042,4114]),(false,[546]),(false,[4162]),(false,[140,2060]),(false,[276,2068]),(false,[8228]),(false,[2116,8260]),(false,[1104]),(false,[8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_2_0_0 : frontier 4 3 f2436_state_r14_0_2_1_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_2_0_0 : cutEval 4 f2436_state_r14_0_2_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_2_2_0_0]
  rfl
def f2436_state_r14_0_2_1_2_2_0_1 : CutState := ⟨11,[1041,10242,8720,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,4106]),(false,[146,4114]),(false,[546,1058]),(false,[4162]),(false,[140,2060]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[208]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_2_0_1 : frontier 4 3 f2436_state_r14_0_2_1_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_2_0_1 : cutEval 4 f2436_state_r14_0_2_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_2_2_0_1]
  rfl
def f2436_state_r14_0_2_1_2_2_0_2 : CutState := ⟨11,[4113,10242,8720,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,4106]),(false,[146,1042]),(false,[1058]),(false,[4162]),(false,[140,2060]),(false,[276,2068]),(false,[8228]),(false,[2116,8260]),(false,[208,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r14_0_2_1_2_2_0_2 : frontier 4 4 f2436_state_r14_0_2_1_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_2_0_2 : cutEval 4 f2436_state_r14_0_2_1_2_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_2_2_0_2]
  rfl
def f2436_state_r14_0_2_1_2_2_0_3 : CutState := ⟨11,[10242,8720,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[4162]),(false,[140,2060]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_2_0_3 : frontier 4 3 f2436_state_r14_0_2_1_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_2_0_3 : cutEval 4 f2436_state_r14_0_2_1_2_2_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_2_2_0_3]
  rfl
def f2436_state_r14_0_2_1_2_2_0 : CutState := ⟨12,[10242,8720,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[4162]),(false,[140,2060]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_2_2_0 : frontier 4 1 f2436_state_r14_0_2_1_2_2_0 = [f2436_state_r14_0_2_1_2_2_0_0, f2436_state_r14_0_2_1_2_2_0_1, f2436_state_r14_0_2_1_2_2_0_2, f2436_state_r14_0_2_1_2_2_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_2_2_0 : cutEval 4 f2436_state_r14_0_2_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_2_2_0]
  simp [f2436_done_r14_0_2_1_2_2_0_0, f2436_done_r14_0_2_1_2_2_0_1, f2436_done_r14_0_2_1_2_2_0_2, f2436_done_r14_0_2_1_2_2_0_3]
end ShanDenseSearch
