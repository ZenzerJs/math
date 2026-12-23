import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_1_4_1_1_2 : CutState := ⟨12,[9232,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[290,1058]),(false,[322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_1_4_1_1_2 : frontier 4 4 f2436_state_r11_0_1_4_1_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1_2 : cutEval 4 f2436_state_r11_0_1_4_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_4_1_1_2]
  rfl
def f2436_state_r11_0_1_4_1_1_3 : CutState := ⟨12,[9248,8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,266,1034,2058]),(false,[]),(false,[162,290]),(false,[322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[]),(false,[]),(false,[592]),(false,[224,4192])],0,11⟩
theorem f2436_children_r11_0_1_4_1_1_3 : frontier 4 1 f2436_state_r11_0_1_4_1_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1_3 : cutEval 4 f2436_state_r11_0_1_4_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_1_1_3]
  rfl
def f2436_state_r11_0_1_4_1_1_4 : CutState := ⟨12,[8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r11_0_1_4_1_1_4 : frontier 4 1 f2436_state_r11_0_1_4_1_1_4 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1_4 : cutEval 4 f2436_state_r11_0_1_4_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_1_1_4]
  rfl
def f2436_state_r11_0_1_4_1_1 : CutState := ⟨13,[8706,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[224,1120,4192])],1,11⟩
theorem f2436_children_r11_0_1_4_1_1 : frontier 4 1 f2436_state_r11_0_1_4_1_1 = [f2436_state_r11_0_1_4_1_1_0, f2436_state_r11_0_1_4_1_1_1, f2436_state_r11_0_1_4_1_1_2, f2436_state_r11_0_1_4_1_1_3, f2436_state_r11_0_1_4_1_1_4] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_1 : cutEval 4 f2436_state_r11_0_1_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_1_1]
  simp [f2436_done_r11_0_1_4_1_1_0, f2436_done_r11_0_1_4_1_1_1, f2436_done_r11_0_1_4_1_1_2, f2436_done_r11_0_1_4_1_1_3, f2436_done_r11_0_1_4_1_1_4]
def f2436_state_r11_0_1_4_1_2_0 : CutState := ⟨12,[9217,8720,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[1060]),(false,[196]),(false,[2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_1_4_1_2_0 : frontier 4 4 f2436_state_r11_0_1_4_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_2_0 : cutEval 4 f2436_state_r11_0_1_4_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_4_1_2_0]
  rfl
def f2436_state_r11_0_1_4_1_2_1 : CutState := ⟨12,[9218,8720,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[]),(false,[1060]),(false,[]),(false,[2128,4176]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_1_4_1_2_1 : frontier 4 1 f2436_state_r11_0_1_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_2_1 : cutEval 4 f2436_state_r11_0_1_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_1_2_1]
  rfl
def f2436_state_r11_0_1_4_1_2_2 : CutState := ⟨12,[9224,8720,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[1060]),(false,[196,2116,4164]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r11_0_1_4_1_2_2 : frontier 4 4 f2436_state_r11_0_1_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_2_2 : cutEval 4 f2436_state_r11_0_1_4_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_4_1_2_2]
  rfl
def f2436_state_r11_0_1_4_1_2_3 : CutState := ⟨12,[9248,8720,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[]),(false,[]),(false,[2116,4164]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r11_0_1_4_1_2_3 : frontier 4 1 f2436_state_r11_0_1_4_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_4_1_2_3 : cutEval 4 f2436_state_r11_0_1_4_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_4_1_2_3]
  rfl
end ShanDenseSearch
