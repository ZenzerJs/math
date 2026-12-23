import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_2_3_3_0 : CutState := ⟨13,[9217,8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r1_0_2_3_3_0 : frontier 4 5 f2436_state_r1_0_2_3_3_0 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_3_0 : cutEval 4 f2436_state_r1_0_2_3_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_3_3_0]
  rfl
def f2436_state_r1_0_2_3_3_1 : CutState := ⟨13,[9218,8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[276,1044]),(false,[548,1060,8228]),(false,[324,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r1_0_2_3_3_1 : frontier 4 2 f2436_state_r1_0_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_3_1 : cutEval 4 f2436_state_r1_0_2_3_3_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_3_1]
  rfl
def f2436_state_r1_0_2_3_3_2 : CutState := ⟨13,[9220,8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[274,1042]),(false,[546,1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[148,276,2068,4116]),(false,[548]),(false,[196,324,2116,4164]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r1_0_2_3_3_2 : frontier 4 2 f2436_state_r1_0_2_3_3_2 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_3_2 : cutEval 4 f2436_state_r1_0_2_3_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_3_2]
  rfl
def f2436_state_r1_0_2_3_3_3 : CutState := ⟨13,[9248,8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[274,1042]),(false,[546]),(false,[322,2114,4162,8258]),(false,[140,1036,2060]),(false,[276,1044]),(false,[548]),(false,[324,2116,4164,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r1_0_2_3_3_3 : frontier 4 2 f2436_state_r1_0_2_3_3_3 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_3_3 : cutEval 4 f2436_state_r1_0_2_3_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_3_3]
  rfl
def f2436_state_r1_0_2_3_3_4 : CutState := ⟨13,[8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r1_0_2_3_3_4 : frontier 4 1 f2436_state_r1_0_2_3_3_4 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_3_4 : cutEval 4 f2436_state_r1_0_2_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_3_4]
  rfl
def f2436_state_r1_0_2_3_3 : CutState := ⟨14,[8720,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r1_0_2_3_3 : frontier 4 1 f2436_state_r1_0_2_3_3 = [f2436_state_r1_0_2_3_3_0, f2436_state_r1_0_2_3_3_1, f2436_state_r1_0_2_3_3_2, f2436_state_r1_0_2_3_3_3, f2436_state_r1_0_2_3_3_4] := by decide +kernel
theorem f2436_done_r1_0_2_3_3 : cutEval 4 f2436_state_r1_0_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_3]
  simp [f2436_done_r1_0_2_3_3_0, f2436_done_r1_0_2_3_3_1, f2436_done_r1_0_2_3_3_2, f2436_done_r1_0_2_3_3_3, f2436_done_r1_0_2_3_3_4]
def f2436_state_r1_0_2_3_4_0 : CutState := ⟨13,[9217,8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,8260]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r1_0_2_3_4_0 : frontier 4 5 f2436_state_r1_0_2_3_4_0 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_4_0 : cutEval 4 f2436_state_r1_0_2_3_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_3_4_0]
  rfl
def f2436_state_r1_0_2_3_4_1 : CutState := ⟨13,[9218,8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[292,1060]),(false,[324,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r1_0_2_3_4_1 : frontier 4 2 f2436_state_r1_0_2_3_4_1 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_4_1 : cutEval 4 f2436_state_r1_0_2_3_4_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_4_1]
  rfl
end ShanDenseSearch
