import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block28
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_2_4_1_1 : CutState := ⟨13,[8708,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_4_1_1 : frontier 4 5 f2436_state_r11_0_2_4_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_1_1 : cutEval 4 f2436_state_r11_0_2_4_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_2_4_1_1]
  rfl
def f2436_state_r11_0_2_4_1_2 : CutState := ⟨13,[8720,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_4_1_2 : frontier 4 4 f2436_state_r11_0_2_4_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_1_2 : cutEval 4 f2436_state_r11_0_2_4_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_4_1_2]
  rfl
def f2436_state_r11_0_2_4_1_3 : CutState := ⟨13,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r11_0_2_4_1_3 : frontier 4 1 f2436_state_r11_0_2_4_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_1_3 : cutEval 4 f2436_state_r11_0_2_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_4_1_3]
  rfl
def f2436_state_r11_0_2_4_1 : CutState := ⟨14,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r11_0_2_4_1 : frontier 4 1 f2436_state_r11_0_2_4_1 = [f2436_state_r11_0_2_4_1_0, f2436_state_r11_0_2_4_1_1, f2436_state_r11_0_2_4_1_2, f2436_state_r11_0_2_4_1_3] := by decide +kernel
theorem f2436_done_r11_0_2_4_1 : cutEval 4 f2436_state_r11_0_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_4_1]
  simp [f2436_done_r11_0_2_4_1_0, f2436_done_r11_0_2_4_1_1, f2436_done_r11_0_2_4_1_2, f2436_done_r11_0_2_4_1_3]
def f2436_state_r11_0_2_4_2_0 : CutState := ⟨13,[8705,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[8260]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_4_2_0 : frontier 4 4 f2436_state_r11_0_2_4_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_2_0 : cutEval 4 f2436_state_r11_0_2_4_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_4_2_0]
  rfl
def f2436_state_r11_0_2_4_2_1 : CutState := ⟨13,[8706,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_4_2_1 : frontier 4 5 f2436_state_r11_0_2_4_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_2_1 : cutEval 4 f2436_state_r11_0_2_4_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_2_4_2_1]
  rfl
def f2436_state_r11_0_2_4_2_2 : CutState := ⟨13,[8720,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_4_2_2 : frontier 4 4 f2436_state_r11_0_2_4_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_2_2 : cutEval 4 f2436_state_r11_0_2_4_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_4_2_2]
  rfl
def f2436_state_r11_0_2_4_2_3 : CutState := ⟨13,[4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r11_0_2_4_2_3 : frontier 4 1 f2436_state_r11_0_2_4_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_2_4_2_3 : cutEval 4 f2436_state_r11_0_2_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_4_2_3]
  rfl
end ShanDenseSearch
