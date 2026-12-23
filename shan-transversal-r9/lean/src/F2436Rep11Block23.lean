import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_2_1_2_4 : CutState := ⟨13,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r11_0_2_1_2_4 : frontier 4 1 f2436_state_r11_0_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r11_0_2_1_2_4 : cutEval 4 f2436_state_r11_0_2_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_1_2_4]
  rfl
def f2436_state_r11_0_2_1_2 : CutState := ⟨14,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r11_0_2_1_2 : frontier 4 1 f2436_state_r11_0_2_1_2 = [f2436_state_r11_0_2_1_2_0, f2436_state_r11_0_2_1_2_1, f2436_state_r11_0_2_1_2_2, f2436_state_r11_0_2_1_2_3, f2436_state_r11_0_2_1_2_4] := by decide +kernel
theorem f2436_done_r11_0_2_1_2 : cutEval 4 f2436_state_r11_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_1_2]
  simp [f2436_done_r11_0_2_1_2_0, f2436_done_r11_0_2_1_2_1, f2436_done_r11_0_2_1_2_2, f2436_done_r11_0_2_1_2_3, f2436_done_r11_0_2_1_2_4]
def f2436_state_r11_0_2_1_3 : CutState := ⟨14,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r11_0_2_1_3 : frontier 4 1 f2436_state_r11_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_2_1_3 : cutEval 4 f2436_state_r11_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_1_3]
  rfl
def f2436_state_r11_0_2_1 : CutState := ⟨15,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r11_0_2_1 : frontier 4 1 f2436_state_r11_0_2_1 = [f2436_state_r11_0_2_1_0, f2436_state_r11_0_2_1_1, f2436_state_r11_0_2_1_2, f2436_state_r11_0_2_1_3] := by decide +kernel
theorem f2436_done_r11_0_2_1 : cutEval 4 f2436_state_r11_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_1]
  simp [f2436_done_r11_0_2_1_0, f2436_done_r11_0_2_1_1, f2436_done_r11_0_2_1_2, f2436_done_r11_0_2_1_3]
def f2436_state_r11_0_2_2_0 : CutState := ⟨14,[4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r11_0_2_2_0 : frontier 4 4 f2436_state_r11_0_2_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_2_2_0 : cutEval 4 f2436_state_r11_0_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_2_0]
  rfl
def f2436_state_r11_0_2_2_1_0 : CutState := ⟨13,[8705,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_0_2_2_1_0 : frontier 4 2 f2436_state_r11_0_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r11_0_2_2_1_0 : cutEval 4 f2436_state_r11_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_2_2_1_0]
  rfl
def f2436_state_r11_0_2_2_1_1 : CutState := ⟨13,[8708,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_0_2_2_1_1 : frontier 4 5 f2436_state_r11_0_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_2_1_1 : cutEval 4 f2436_state_r11_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_2_2_1_1]
  rfl
def f2436_state_r11_0_2_2_1_2 : CutState := ⟨13,[8720,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r11_0_2_2_1_2 : frontier 4 2 f2436_state_r11_0_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r11_0_2_2_1_2 : cutEval 4 f2436_state_r11_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_2_2_1_2]
  rfl
end ShanDenseSearch
