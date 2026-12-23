import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_0_4_1_1_2 : CutState := ⟨12,[9232,8708,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060]),(false,[2068]),(false,[292,1060]),(false,[324,2116]),(false,[592,2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_0_4_1_1_2 : frontier 4 4 f2436_state_r11_0_0_4_1_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_1_2 : cutEval 4 f2436_state_r11_0_0_4_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_0_4_1_1_2]
  rfl
def f2436_state_r11_0_0_4_1_1_3 : CutState := ⟨12,[9248,8708,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060]),(false,[]),(false,[164,292]),(false,[324,2116]),(false,[592]),(false,[224,4192])],0,11⟩
theorem f2436_children_r11_0_0_4_1_1_3 : frontier 4 1 f2436_state_r11_0_0_4_1_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_1_3 : cutEval 4 f2436_state_r11_0_0_4_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_4_1_1_3]
  rfl
def f2436_state_r11_0_0_4_1_1_4 : CutState := ⟨12,[8708,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060]),(false,[2068]),(false,[164,292,1060]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r11_0_0_4_1_1_4 : frontier 4 1 f2436_state_r11_0_0_4_1_1_4 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_1_4 : cutEval 4 f2436_state_r11_0_0_4_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_4_1_1_4]
  rfl
def f2436_state_r11_0_0_4_1_1 : CutState := ⟨13,[8708,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060]),(false,[2068]),(false,[164,292,1060]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r11_0_0_4_1_1 : frontier 4 1 f2436_state_r11_0_0_4_1_1 = [f2436_state_r11_0_0_4_1_1_0, f2436_state_r11_0_0_4_1_1_1, f2436_state_r11_0_0_4_1_1_2, f2436_state_r11_0_0_4_1_1_3, f2436_state_r11_0_0_4_1_1_4] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_1 : cutEval 4 f2436_state_r11_0_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_4_1_1]
  simp [f2436_done_r11_0_0_4_1_1_0, f2436_done_r11_0_0_4_1_1_1, f2436_done_r11_0_0_4_1_1_2, f2436_done_r11_0_0_4_1_1_3, f2436_done_r11_0_0_4_1_1_4]
def f2436_state_r11_0_0_4_1_2_0 : CutState := ⟨12,[9217,8720,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[2066,4114]),(false,[1058]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[2068]),(false,[1060,8228]),(false,[196,324,8260]),(false,[2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_0_4_1_2_0 : frontier 4 4 f2436_state_r11_0_0_4_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_2_0 : cutEval 4 f2436_state_r11_0_0_4_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_0_4_1_2_0]
  rfl
def f2436_state_r11_0_0_4_1_2_1 : CutState := ⟨12,[9220,8720,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[1058]),(false,[]),(false,[140,268,2060]),(false,[2068]),(false,[]),(false,[196,324,2116]),(false,[2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_0_4_1_2_1 : frontier 4 1 f2436_state_r11_0_0_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_2_1 : cutEval 4 f2436_state_r11_0_0_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_4_1_2_1]
  rfl
def f2436_state_r11_0_0_4_1_2_2 : CutState := ⟨12,[9224,8720,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,2058]),(false,[2066,4114]),(false,[1058]),(false,[194,2114,4162]),(false,[140,268,2060]),(false,[2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_0_4_1_2_2 : frontier 4 4 f2436_state_r11_0_0_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_2_2 : cutEval 4 f2436_state_r11_0_0_4_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_0_4_1_2_2]
  rfl
def f2436_state_r11_0_0_4_1_2_3 : CutState := ⟨12,[9248,8720,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[]),(false,[324,2116,8260]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r11_0_0_4_1_2_3 : frontier 4 1 f2436_state_r11_0_0_4_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_0_4_1_2_3 : cutEval 4 f2436_state_r11_0_0_4_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_0_4_1_2_3]
  rfl
end ShanDenseSearch
