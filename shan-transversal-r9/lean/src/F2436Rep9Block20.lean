import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_0_2_2 : CutState := ⟨13,[9220,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,1042,8210]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_0_2_2 : frontier 4 1 f2436_state_r9_0_2_0_2_2 = [f2436_state_r9_0_2_0_2_2_0, f2436_state_r9_0_2_0_2_2_1, f2436_state_r9_0_2_0_2_2_2] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_2 : cutEval 4 f2436_state_r9_0_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_2_2]
  simp [f2436_done_r9_0_2_0_2_2_0, f2436_done_r9_0_2_0_2_2_1, f2436_done_r9_0_2_0_2_2_2]
def f2436_state_r9_0_2_0_2_3 : CutState := ⟨13,[9232,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,4114]),(false,[290,1058,8226]),(false,[322,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r9_0_2_0_2_3 : frontier 4 4 f2436_state_r9_0_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_3 : cutEval 4 f2436_state_r9_0_2_0_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_0_2_3]
  rfl
def f2436_state_r9_0_2_0_2_4 : CutState := ⟨13,[9248,4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034]),(false,[274,1042,8210]),(false,[162,290,4130]),(false,[322,4162,8258]),(false,[140,1036,2060]),(false,[532]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r9_0_2_0_2_4 : frontier 4 4 f2436_state_r9_0_2_0_2_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_4 : cutEval 4 f2436_state_r9_0_2_0_2_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_0_2_4]
  rfl
def f2436_state_r9_0_2_0_2_5 : CutState := ⟨13,[4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_0_2_5 : frontier 4 1 f2436_state_r9_0_2_0_2_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_2_5 : cutEval 4 f2436_state_r9_0_2_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_2_5]
  rfl
def f2436_state_r9_0_2_0_2 : CutState := ⟨14,[4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_2_0_2 : frontier 4 1 f2436_state_r9_0_2_0_2 = [f2436_state_r9_0_2_0_2_0, f2436_state_r9_0_2_0_2_1, f2436_state_r9_0_2_0_2_2, f2436_state_r9_0_2_0_2_3, f2436_state_r9_0_2_0_2_4, f2436_state_r9_0_2_0_2_5] := by decide +kernel
theorem f2436_done_r9_0_2_0_2 : cutEval 4 f2436_state_r9_0_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_2]
  simp [f2436_done_r9_0_2_0_2_0, f2436_done_r9_0_2_0_2_1, f2436_done_r9_0_2_0_2_2, f2436_done_r9_0_2_0_2_3, f2436_done_r9_0_2_0_2_4, f2436_done_r9_0_2_0_2_5]
def f2436_state_r9_0_2_0_3 : CutState := ⟨14,[2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r9_0_2_0_3 : frontier 4 1 f2436_state_r9_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_3 : cutEval 4 f2436_state_r9_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_3]
  rfl
def f2436_state_r9_0_2_0 : CutState := ⟨15,[2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r9_0_2_0 : frontier 4 1 f2436_state_r9_0_2_0 = [f2436_state_r9_0_2_0_0, f2436_state_r9_0_2_0_1, f2436_state_r9_0_2_0_2, f2436_state_r9_0_2_0_3] := by decide +kernel
theorem f2436_done_r9_0_2_0 : cutEval 4 f2436_state_r9_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0]
  simp [f2436_done_r9_0_2_0_0, f2436_done_r9_0_2_0_1, f2436_done_r9_0_2_0_2, f2436_done_r9_0_2_0_3]
def f2436_state_r9_0_2_1_0_0 : CutState := ⟨13,[9217,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r9_0_2_1_0_0 : frontier 4 3 f2436_state_r9_0_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_1_0_0 : cutEval 4 f2436_state_r9_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_1_0_0]
  rfl
end ShanDenseSearch
