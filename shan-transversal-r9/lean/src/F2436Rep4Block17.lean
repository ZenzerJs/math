import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block15
import F2436Rep4Block16
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_2_0_3_3 : CutState := ⟨13,[9232,8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r4_0_2_0_3_3 : frontier 4 3 f2436_state_r4_0_2_0_3_3 = [] := by decide +kernel
theorem f2436_done_r4_0_2_0_3_3 : cutEval 4 f2436_state_r4_0_2_0_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_2_0_3_3]
  rfl
def f2436_state_r4_0_2_0_3_4 : CutState := ⟨13,[8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r4_0_2_0_3_4 : frontier 4 1 f2436_state_r4_0_2_0_3_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_0_3_4 : cutEval 4 f2436_state_r4_0_2_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_0_3_4]
  rfl
def f2436_state_r4_0_2_0_3 : CutState := ⟨14,[8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r4_0_2_0_3 : frontier 4 1 f2436_state_r4_0_2_0_3 = [f2436_state_r4_0_2_0_3_0, f2436_state_r4_0_2_0_3_1, f2436_state_r4_0_2_0_3_2, f2436_state_r4_0_2_0_3_3, f2436_state_r4_0_2_0_3_4] := by decide +kernel
theorem f2436_done_r4_0_2_0_3 : cutEval 4 f2436_state_r4_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_0_3]
  simp [f2436_done_r4_0_2_0_3_0, f2436_done_r4_0_2_0_3_1, f2436_done_r4_0_2_0_3_2, f2436_done_r4_0_2_0_3_3, f2436_done_r4_0_2_0_3_4]
def f2436_state_r4_0_2_0_4 : CutState := ⟨14,[4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_0_4 : frontier 4 1 f2436_state_r4_0_2_0_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_0_4 : cutEval 4 f2436_state_r4_0_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_0_4]
  rfl
def f2436_state_r4_0_2_0 : CutState := ⟨15,[4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_0 : frontier 4 1 f2436_state_r4_0_2_0 = [f2436_state_r4_0_2_0_0, f2436_state_r4_0_2_0_1, f2436_state_r4_0_2_0_2, f2436_state_r4_0_2_0_3, f2436_state_r4_0_2_0_4] := by decide +kernel
theorem f2436_done_r4_0_2_0 : cutEval 4 f2436_state_r4_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_0]
  simp [f2436_done_r4_0_2_0_0, f2436_done_r4_0_2_0_1, f2436_done_r4_0_2_0_2, f2436_done_r4_0_2_0_3, f2436_done_r4_0_2_0_4]
def f2436_state_r4_0_2_1_0 : CutState := ⟨14,[8705,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_1_0 : frontier 4 3 f2436_state_r4_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_0 : cutEval 4 f2436_state_r4_0_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_2_1_0]
  rfl
def f2436_state_r4_0_2_1_1_0 : CutState := ⟨13,[9217,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_0_2_1_1_0 : frontier 4 6 f2436_state_r4_0_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_1_0 : cutEval 4 f2436_state_r4_0_2_1_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_0_2_1_1_0]
  rfl
def f2436_state_r4_0_2_1_1_1 : CutState := ⟨13,[9218,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[]),(false,[]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_0_2_1_1_1 : frontier 4 1 f2436_state_r4_0_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_1_1 : cutEval 4 f2436_state_r4_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_1_1_1]
  rfl
end ShanDenseSearch
