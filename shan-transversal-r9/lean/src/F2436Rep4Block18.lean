import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_2_1_1_2 : CutState := ⟨13,[9232,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[1036,2060,4108]),(false,[148,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r4_0_2_1_1_2 : frontier 4 2 f2436_state_r4_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_1_2 : cutEval 4 f2436_state_r4_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_2_1_1_2]
  rfl
def f2436_state_r4_0_2_1_1_3 : CutState := ⟨13,[9248,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[1036,2060,4108]),(false,[1044]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r4_0_2_1_1_3 : frontier 4 2 f2436_state_r4_0_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_1_3 : cutEval 4 f2436_state_r4_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_2_1_1_3]
  rfl
def f2436_state_r4_0_2_1_1_4 : CutState := ⟨13,[8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_1_1_4 : frontier 4 1 f2436_state_r4_0_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_1_4 : cutEval 4 f2436_state_r4_0_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_1_1_4]
  rfl
def f2436_state_r4_0_2_1_1 : CutState := ⟨14,[8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_0_2_1_1 : frontier 4 1 f2436_state_r4_0_2_1_1 = [f2436_state_r4_0_2_1_1_0, f2436_state_r4_0_2_1_1_1, f2436_state_r4_0_2_1_1_2, f2436_state_r4_0_2_1_1_3, f2436_state_r4_0_2_1_1_4] := by decide +kernel
theorem f2436_done_r4_0_2_1_1 : cutEval 4 f2436_state_r4_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_1_1]
  simp [f2436_done_r4_0_2_1_1_0, f2436_done_r4_0_2_1_1_1, f2436_done_r4_0_2_1_1_2, f2436_done_r4_0_2_1_1_3, f2436_done_r4_0_2_1_1_4]
def f2436_state_r4_0_2_1_2 : CutState := ⟨14,[8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_0_2_1_2 : frontier 4 7 f2436_state_r4_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_2 : cutEval 4 f2436_state_r4_0_2_1_2 = false := by
  rw [← frontier_correct 4 7, f2436_children_r4_0_2_1_2]
  rfl
def f2436_state_r4_0_2_1_3 : CutState := ⟨14,[8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r4_0_2_1_3 : frontier 4 7 f2436_state_r4_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_3 : cutEval 4 f2436_state_r4_0_2_1_3 = false := by
  rw [← frontier_correct 4 7, f2436_children_r4_0_2_1_3]
  rfl
def f2436_state_r4_0_2_1_4 : CutState := ⟨14,[4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_1_4 : frontier 4 1 f2436_state_r4_0_2_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_2_1_4 : cutEval 4 f2436_state_r4_0_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_1_4]
  rfl
def f2436_state_r4_0_2_1 : CutState := ⟨15,[4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r4_0_2_1 : frontier 4 1 f2436_state_r4_0_2_1 = [f2436_state_r4_0_2_1_0, f2436_state_r4_0_2_1_1, f2436_state_r4_0_2_1_2, f2436_state_r4_0_2_1_3, f2436_state_r4_0_2_1_4] := by decide +kernel
theorem f2436_done_r4_0_2_1 : cutEval 4 f2436_state_r4_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_2_1]
  simp [f2436_done_r4_0_2_1_0, f2436_done_r4_0_2_1_1, f2436_done_r4_0_2_1_2, f2436_done_r4_0_2_1_3, f2436_done_r4_0_2_1_4]
end ShanDenseSearch
