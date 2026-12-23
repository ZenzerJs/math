import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_2_2_0 : CutState := ⟨14,[8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_2_0 : frontier 4 3 f2436_state_r4_0_2_2_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_0 : cutEval 4 f2436_state_r4_0_2_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_2_2_0]
  rfl
def f2436_state_r4_0_2_2_1_0 : CutState := ⟨13,[9217,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_0_2_2_1_0 : frontier 4 5 f2436_state_r4_0_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_1_0 : cutEval 4 f2436_state_r4_0_2_2_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_2_2_1_0]
  rfl
def f2436_state_r4_0_2_2_1_1 : CutState := ⟨13,[9220,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042]),(false,[162,1058]),(false,[]),(false,[140,2060]),(false,[]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_0_2_2_1_1 : frontier 4 1 f2436_state_r4_0_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_1_1 : cutEval 4 f2436_state_r4_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_2_1_1]
  rfl
def f2436_state_r4_0_2_2_1_2 : CutState := ⟨13,[9232,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[1034,2058,4106]),(false,[146,2066,4114]),(false,[1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r4_0_2_2_1_2 : frontier 4 2 f2436_state_r4_0_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_1_2 : cutEval 4 f2436_state_r4_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_2_2_1_2]
  rfl
def f2436_state_r4_0_2_2_1_3 : CutState := ⟨13,[9248,8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[1034,2058,4106]),(false,[1042]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[]),(false,[8260]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r4_0_2_2_1_3 : frontier 4 2 f2436_state_r4_0_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_1_3 : cutEval 4 f2436_state_r4_0_2_2_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_2_2_1_3]
  rfl
def f2436_state_r4_0_2_2_1_4 : CutState := ⟨13,[8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_2_1_4 : frontier 4 1 f2436_state_r4_0_2_2_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_1_4 : cutEval 4 f2436_state_r4_0_2_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_2_1_4]
  rfl
def f2436_state_r4_0_2_2_1 : CutState := ⟨14,[8706,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_2_1 : frontier 4 1 f2436_state_r4_0_2_2_1 = [f2436_state_r4_0_2_2_1_0, f2436_state_r4_0_2_2_1_1, f2436_state_r4_0_2_2_1_2, f2436_state_r4_0_2_2_1_3, f2436_state_r4_0_2_2_1_4] := by decide +kernel
theorem f2436_done_r4_0_2_2_1 : cutEval 4 f2436_state_r4_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_2_1]
  simp [f2436_done_r4_0_2_2_1_0, f2436_done_r4_0_2_2_1_1, f2436_done_r4_0_2_2_1_2, f2436_done_r4_0_2_2_1_3, f2436_done_r4_0_2_2_1_4]
def f2436_state_r4_0_2_2_2 : CutState := ⟨14,[8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_0_2_2_2 : frontier 4 6 f2436_state_r4_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_2_2_2 : cutEval 4 f2436_state_r4_0_2_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_0_2_2_2]
  rfl
end ShanDenseSearch
