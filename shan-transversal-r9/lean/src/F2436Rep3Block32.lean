import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_2_1_1_1 : CutState := ⟨12,[10256,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_1_1_1 : frontier 4 1 f2436_state_r3_0_2_2_1_1_1 = [f2436_state_r3_0_2_2_1_1_1_0, f2436_state_r3_0_2_2_1_1_1_1, f2436_state_r3_0_2_2_1_1_1_2, f2436_state_r3_0_2_2_1_1_1_3, f2436_state_r3_0_2_2_1_1_1_4] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_1 : cutEval 4 f2436_state_r3_0_2_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_1_1_1]
  simp [f2436_done_r3_0_2_2_1_1_1_0, f2436_done_r3_0_2_2_1_1_1_1, f2436_done_r3_0_2_2_1_1_1_2, f2436_done_r3_0_2_2_1_1_1_3, f2436_done_r3_0_2_2_1_1_1_4]
def f2436_state_r3_0_2_2_1_1_2_0 : CutState := ⟨11,[145,10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138]),(false,[2066]),(false,[162,4130]),(false,[4162]),(false,[140,1036]),(false,[8212]),(false,[]),(false,[8260]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_2_1_1_2_0 : frontier 4 2 f2436_state_r3_0_2_2_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_0 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_2_1_1_2_0]
  rfl
def f2436_state_r3_0_2_2_1_1_2_1 : CutState := ⟨11,[529,10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[1034]),(false,[2066]),(false,[162,1058]),(false,[2114]),(false,[1036]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r3_0_2_2_1_1_2_1 : frontier 4 4 f2436_state_r3_0_2_2_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_1 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_1_1_2_1]
  rfl
def f2436_state_r3_0_2_2_1_1_2_2 : CutState := ⟨11,[1041,10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[1034]),(false,[2066]),(false,[1058,4130]),(false,[]),(false,[140,1036]),(false,[8212]),(false,[1060]),(false,[]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_2_1_1_2_2 : frontier 4 1 f2436_state_r3_0_2_2_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_2 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_1_1_2_2]
  rfl
def f2436_state_r3_0_2_2_1_1_2_3 : CutState := ⟨11,[4113,10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_2_1_1_2_3 : frontier 4 4 f2436_state_r3_0_2_2_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_3 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_1_1_2_3]
  rfl
def f2436_state_r3_0_2_2_1_1_2_4 : CutState := ⟨11,[8209,10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[2066]),(false,[162,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[]),(false,[]),(false,[8260]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_2_1_1_2_4 : frontier 4 1 f2436_state_r3_0_2_2_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_4 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_1_1_2_4]
  rfl
def f2436_state_r3_0_2_2_1_1_2_5 : CutState := ⟨11,[10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_2_1_1_2_5 : frontier 4 3 f2436_state_r3_0_2_2_1_1_2_5 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2_5 : cutEval 4 f2436_state_r3_0_2_2_1_1_2_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_1_1_2_5]
  rfl
def f2436_state_r3_0_2_2_1_1_2 : CutState := ⟨12,[10272,6152,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_2_1_1_2 : frontier 4 1 f2436_state_r3_0_2_2_1_1_2 = [f2436_state_r3_0_2_2_1_1_2_0, f2436_state_r3_0_2_2_1_1_2_1, f2436_state_r3_0_2_2_1_1_2_2, f2436_state_r3_0_2_2_1_1_2_3, f2436_state_r3_0_2_2_1_1_2_4, f2436_state_r3_0_2_2_1_1_2_5] := by decide +kernel
theorem f2436_done_r3_0_2_2_1_1_2 : cutEval 4 f2436_state_r3_0_2_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_1_1_2]
  simp [f2436_done_r3_0_2_2_1_1_2_0, f2436_done_r3_0_2_2_1_1_2_1, f2436_done_r3_0_2_2_1_1_2_2, f2436_done_r3_0_2_2_1_1_2_3, f2436_done_r3_0_2_2_1_1_2_4, f2436_done_r3_0_2_2_1_1_2_5]
end ShanDenseSearch
