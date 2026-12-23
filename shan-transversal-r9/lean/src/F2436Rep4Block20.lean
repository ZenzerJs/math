import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_2_2_3 : CutState := ⟨14,[8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r4_0_2_2_3 : frontier 4 6 f2436_state_r4_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_3 : cutEval 4 f2436_state_r4_0_2_2_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_0_2_2_3]
  rfl
def f2436_state_r4_0_2_2_4 : CutState := ⟨14,[4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_2_4 : frontier 4 1 f2436_state_r4_0_2_2_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_4 : cutEval 4 f2436_state_r4_0_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_2_4]
  rfl
def f2436_state_r4_0_2_2 : CutState := ⟨15,[4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_2 : frontier 4 1 f2436_state_r4_0_2_2 = [f2436_state_r4_0_2_2_0, f2436_state_r4_0_2_2_1, f2436_state_r4_0_2_2_2, f2436_state_r4_0_2_2_3, f2436_state_r4_0_2_2_4] := by decide +kernel
theorem f2436_done_r4_0_2_2 : cutEval 4 f2436_state_r4_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_2]
  simp [f2436_done_r4_0_2_2_0, f2436_done_r4_0_2_2_1, f2436_done_r4_0_2_2_2, f2436_done_r4_0_2_2_3, f2436_done_r4_0_2_2_4]
def f2436_state_r4_0_2_3_0 : CutState := ⟨14,[8705,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r4_0_2_3_0 : frontier 4 4 f2436_state_r4_0_2_3_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_3_0 : cutEval 4 f2436_state_r4_0_2_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_2_3_0]
  rfl
def f2436_state_r4_0_2_3_1_0_0 : CutState := ⟨12,[6160,9217,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,322]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r4_0_2_3_1_0_0 : frontier 4 4 f2436_state_r4_0_2_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_3_1_0_0 : cutEval 4 f2436_state_r4_0_2_3_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_2_3_1_0_0]
  rfl
def f2436_state_r4_0_2_3_1_0_1 : CutState := ⟨12,[6176,9217,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,1036,2060]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_2_3_1_0_1 : frontier 4 4 f2436_state_r4_0_2_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_2_3_1_0_1 : cutEval 4 f2436_state_r4_0_2_3_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_2_3_1_0_1]
  rfl
def f2436_state_r4_0_2_3_1_0_2 : CutState := ⟨12,[9217,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_2_3_1_0_2 : frontier 4 1 f2436_state_r4_0_2_3_1_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_2_3_1_0_2 : cutEval 4 f2436_state_r4_0_2_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_3_1_0_2]
  rfl
def f2436_state_r4_0_2_3_1_0 : CutState := ⟨13,[9217,8706,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_2_3_1_0 : frontier 4 1 f2436_state_r4_0_2_3_1_0 = [f2436_state_r4_0_2_3_1_0_0, f2436_state_r4_0_2_3_1_0_1, f2436_state_r4_0_2_3_1_0_2] := by decide +kernel
theorem f2436_done_r4_0_2_3_1_0 : cutEval 4 f2436_state_r4_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_3_1_0]
  simp [f2436_done_r4_0_2_3_1_0_0, f2436_done_r4_0_2_3_1_0_1, f2436_done_r4_0_2_3_1_0_2]
end ShanDenseSearch
