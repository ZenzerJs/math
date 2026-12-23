import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block11
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_0_0_2_2 : CutState := ⟨12,[10272,6152,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[8212]),(false,[548,1060]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_0_0_2_2 : frontier 4 3 f2436_state_r3_0_2_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_2_2 : cutEval 4 f2436_state_r3_0_2_0_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_0_0_2_2]
  rfl
def f2436_state_r3_0_2_0_0_2_3 : CutState := ⟨12,[6152,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_0_2_3 : frontier 4 1 f2436_state_r3_0_2_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_2_3 : cutEval 4 f2436_state_r3_0_2_0_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_0_2_3]
  rfl
def f2436_state_r3_0_2_0_0_2 : CutState := ⟨13,[6152,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_0_2 : frontier 4 1 f2436_state_r3_0_2_0_0_2 = [f2436_state_r3_0_2_0_0_2_0, f2436_state_r3_0_2_0_0_2_1, f2436_state_r3_0_2_0_0_2_2, f2436_state_r3_0_2_0_0_2_3] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_2 : cutEval 4 f2436_state_r3_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_0_2]
  simp [f2436_done_r3_0_2_0_0_2_0, f2436_done_r3_0_2_0_0_2_1, f2436_done_r3_0_2_0_0_2_2, f2436_done_r3_0_2_0_0_2_3]
def f2436_state_r3_0_2_0_0_3_0 : CutState := ⟨12,[10244,6160,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[274]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_0_0_3_0 : frontier 4 4 f2436_state_r3_0_2_0_0_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_3_0 : cutEval 4 f2436_state_r3_0_2_0_0_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_0_3_0]
  rfl
def f2436_state_r3_0_2_0_0_3_1 : CutState := ⟨12,[10272,6160,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,2058,4106]),(false,[274]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[548]),(false,[]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r3_0_2_0_0_3_1 : frontier 4 5 f2436_state_r3_0_2_0_0_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_3_1 : cutEval 4 f2436_state_r3_0_2_0_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_2_0_0_3_1]
  rfl
def f2436_state_r3_0_2_0_0_3_2 : CutState := ⟨12,[6160,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_0_3_2 : frontier 4 1 f2436_state_r3_0_2_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_3_2 : cutEval 4 f2436_state_r3_0_2_0_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_0_3_2]
  rfl
def f2436_state_r3_0_2_0_0_3 : CutState := ⟨13,[6160,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_0_3 : frontier 4 1 f2436_state_r3_0_2_0_0_3 = [f2436_state_r3_0_2_0_0_3_0, f2436_state_r3_0_2_0_0_3_1, f2436_state_r3_0_2_0_0_3_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_3 : cutEval 4 f2436_state_r3_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_0_3]
  simp [f2436_done_r3_0_2_0_0_3_0, f2436_done_r3_0_2_0_0_3_1, f2436_done_r3_0_2_0_0_3_2]
def f2436_state_r3_0_2_0_0_4_0 : CutState := ⟨12,[10244,6176,8706,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,2058,4106]),(false,[274,2066]),(false,[290]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532]),(false,[548,1060]),(false,[]),(false,[336,2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_0_4_0 : frontier 4 4 f2436_state_r3_0_2_0_0_4_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_0_4_0 : cutEval 4 f2436_state_r3_0_2_0_0_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_0_4_0]
  rfl
end ShanDenseSearch
