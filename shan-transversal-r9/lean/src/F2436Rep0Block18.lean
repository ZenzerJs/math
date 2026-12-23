import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_1_0_0_1 : CutState := ⟨12,[10256,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[290,2082]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_1_0_0_1 : frontier 4 1 f2436_state_r0_0_2_1_0_0_1 = [f2436_state_r0_0_2_1_0_0_1_0, f2436_state_r0_0_2_1_0_0_1_1, f2436_state_r0_0_2_1_0_0_1_2, f2436_state_r0_0_2_1_0_0_1_3] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_1 : cutEval 4 f2436_state_r0_0_2_1_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_0_1]
  simp [f2436_done_r0_0_2_1_0_0_1_0, f2436_done_r0_0_2_1_0_0_1_1, f2436_done_r0_0_2_1_0_0_1_2, f2436_done_r0_0_2_1_0_0_1_3]
def f2436_state_r0_0_2_1_0_0_2_0 : CutState := ⟨11,[145,10272,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,1034]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,1036]),(false,[8212]),(false,[548]),(false,[8260]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_2_0 : frontier 4 2 f2436_state_r0_0_2_1_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_2_0 : cutEval 4 f2436_state_r0_0_2_1_0_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_1_0_0_2_0]
  rfl
def f2436_state_r0_0_2_1_0_0_2_1 : CutState := ⟨11,[529,10272,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[1034]),(false,[274,2066]),(false,[162,290,1058]),(false,[322]),(false,[524,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_2_1 : frontier 4 4 f2436_state_r0_0_2_1_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_2_1 : cutEval 4 f2436_state_r0_0_2_1_0_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_2_1]
  rfl
def f2436_state_r0_0_2_1_0_0_2_2 : CutState := ⟨11,[4113,10272,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,524]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r0_0_2_1_0_0_2_2 : frontier 4 4 f2436_state_r0_0_2_1_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_2_2 : cutEval 4 f2436_state_r0_0_2_1_0_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_2_2]
  rfl
def f2436_state_r0_0_2_1_0_0_2_3 : CutState := ⟨11,[10272,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,524,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_0_2_1_0_0_2_3 : frontier 4 4 f2436_state_r0_0_2_1_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_2_3 : cutEval 4 f2436_state_r0_0_2_1_0_0_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_0_2_3]
  rfl
def f2436_state_r0_0_2_1_0_0_2 : CutState := ⟨12,[10272,6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,524,1036]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_0_2_1_0_0_2 : frontier 4 1 f2436_state_r0_0_2_1_0_0_2 = [f2436_state_r0_0_2_1_0_0_2_0, f2436_state_r0_0_2_1_0_0_2_1, f2436_state_r0_0_2_1_0_0_2_2, f2436_state_r0_0_2_1_0_0_2_3] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_2 : cutEval 4 f2436_state_r0_0_2_1_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_0_2]
  simp [f2436_done_r0_0_2_1_0_0_2_0, f2436_done_r0_0_2_1_0_0_2_1, f2436_done_r0_0_2_1_0_0_2_2, f2436_done_r0_0_2_1_0_0_2_3]
def f2436_state_r0_0_2_1_0_0_3 : CutState := ⟨12,[6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_2_1_0_0_3 : frontier 4 1 f2436_state_r0_0_2_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0_3 : cutEval 4 f2436_state_r0_0_2_1_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_0_3]
  rfl
def f2436_state_r0_0_2_1_0_0 : CutState := ⟨13,[6152,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,524,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_2_1_0_0 : frontier 4 1 f2436_state_r0_0_2_1_0_0 = [f2436_state_r0_0_2_1_0_0_0, f2436_state_r0_0_2_1_0_0_1, f2436_state_r0_0_2_1_0_0_2, f2436_state_r0_0_2_1_0_0_3] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_0 : cutEval 4 f2436_state_r0_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_0]
  simp [f2436_done_r0_0_2_1_0_0_0, f2436_done_r0_0_2_1_0_0_1, f2436_done_r0_0_2_1_0_0_2, f2436_done_r0_0_2_1_0_0_3]
end ShanDenseSearch
