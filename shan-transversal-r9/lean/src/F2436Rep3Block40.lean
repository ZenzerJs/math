import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_3_1_1_1_0 : CutState := ⟨11,[145,10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,1034,2058]),(false,[274,2066]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_1_0 : frontier 4 4 f2436_state_r3_0_2_3_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_0 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_3_1_1_1_0]
  rfl
def f2436_state_r3_0_2_3_1_1_1_1 : CutState := ⟨11,[529,10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[1034,2058]),(false,[274,2066]),(false,[290]),(false,[322,2114]),(false,[1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_1_1 : frontier 4 1 f2436_state_r3_0_2_3_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_1 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_1_1]
  rfl
def f2436_state_r3_0_2_3_1_1_1_2 : CutState := ⟨11,[1041,10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034,2058]),(false,[274,2066]),(false,[290,4130]),(false,[2114]),(false,[140,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[1120])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_1_2 : frontier 4 3 f2436_state_r3_0_2_3_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_2 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_1_1_1_2]
  rfl
def f2436_state_r3_0_2_3_1_1_1_3 : CutState := ⟨11,[4113,10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,2058]),(false,[274,2066]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[]),(false,[224,1120])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_1_3 : frontier 4 3 f2436_state_r3_0_2_3_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_3 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_3_1_1_1_3]
  rfl
def f2436_state_r3_0_2_3_1_1_1_4 : CutState := ⟨11,[8209,10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,2058]),(false,[274,2066]),(false,[162,4130]),(false,[194,2114,4162]),(false,[140,1036]),(false,[]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_3_1_1_1_4 : frontier 4 1 f2436_state_r3_0_2_3_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_4 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_1_4]
  rfl
def f2436_state_r3_0_2_3_1_1_1_5 : CutState := ⟨11,[10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[274,2066]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r3_0_2_3_1_1_1_5 : frontier 4 1 f2436_state_r3_0_2_3_1_1_1_5 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1_5 : cutEval 4 f2436_state_r3_0_2_3_1_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_1_5]
  rfl
def f2436_state_r3_0_2_3_1_1_1 : CutState := ⟨12,[10272,6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[274,2066]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r3_0_2_3_1_1_1 : frontier 4 1 f2436_state_r3_0_2_3_1_1_1 = [f2436_state_r3_0_2_3_1_1_1_0, f2436_state_r3_0_2_3_1_1_1_1, f2436_state_r3_0_2_3_1_1_1_2, f2436_state_r3_0_2_3_1_1_1_3, f2436_state_r3_0_2_3_1_1_1_4, f2436_state_r3_0_2_3_1_1_1_5] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_1 : cutEval 4 f2436_state_r3_0_2_3_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_1]
  simp [f2436_done_r3_0_2_3_1_1_1_0, f2436_done_r3_0_2_3_1_1_1_1, f2436_done_r3_0_2_3_1_1_1_2, f2436_done_r3_0_2_3_1_1_1_3, f2436_done_r3_0_2_3_1_1_1_4, f2436_done_r3_0_2_3_1_1_1_5]
def f2436_state_r3_0_2_3_1_1_2 : CutState := ⟨12,[6148,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_2_3_1_1_2 : frontier 4 1 f2436_state_r3_0_2_3_1_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_3_1_1_2 : cutEval 4 f2436_state_r3_0_2_3_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_3_1_1_2]
  rfl
end ShanDenseSearch
