import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_2_0_0_0 : CutState := ⟨13,[8708,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[1042,8210]),(false,[1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r11_0_2_0_0_0 : frontier 4 2 f2436_state_r11_0_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_0_0 : cutEval 4 f2436_state_r11_0_2_0_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_0_2_0_0_0]
  rfl
def f2436_state_r11_0_2_0_0_1 : CutState := ⟨13,[8720,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r11_0_2_0_0_1 : frontier 4 5 f2436_state_r11_0_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_0_1 : cutEval 4 f2436_state_r11_0_2_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_2_0_0_1]
  rfl
def f2436_state_r11_0_2_0_0_2 : CutState := ⟨13,[8736,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r11_0_2_0_0_2 : frontier 4 5 f2436_state_r11_0_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_0_2 : cutEval 4 f2436_state_r11_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_0_2_0_0_2]
  rfl
def f2436_state_r11_0_2_0_0_3 : CutState := ⟨13,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_0_2_0_0_3 : frontier 4 1 f2436_state_r11_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_0_3 : cutEval 4 f2436_state_r11_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_0_0_3]
  rfl
def f2436_state_r11_0_2_0_0 : CutState := ⟨14,[4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_0_2_0_0 : frontier 4 1 f2436_state_r11_0_2_0_0 = [f2436_state_r11_0_2_0_0_0, f2436_state_r11_0_2_0_0_1, f2436_state_r11_0_2_0_0_2, f2436_state_r11_0_2_0_0_3] := by decide +kernel
theorem f2436_done_r11_0_2_0_0 : cutEval 4 f2436_state_r11_0_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_2_0_0]
  simp [f2436_done_r11_0_2_0_0_0, f2436_done_r11_0_2_0_0_1, f2436_done_r11_0_2_0_0_2, f2436_done_r11_0_2_0_0_3]
def f2436_state_r11_0_2_0_1 : CutState := ⟨14,[4612,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9220,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r11_0_2_0_1 : frontier 4 3 f2436_state_r11_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_1 : cutEval 4 f2436_state_r11_0_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_2_0_1]
  rfl
def f2436_state_r11_0_2_0_2_0 : CutState := ⟨13,[8705,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r11_0_2_0_2_0 : frontier 4 4 f2436_state_r11_0_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_2_0 : cutEval 4 f2436_state_r11_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_0_2_0]
  rfl
def f2436_state_r11_0_2_0_2_1 : CutState := ⟨13,[8708,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r11_0_2_0_2_1 : frontier 4 4 f2436_state_r11_0_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_2_0_2_1 : cutEval 4 f2436_state_r11_0_2_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_2_0_2_1]
  rfl
end ShanDenseSearch
