import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block08
import F2436Rep1Block12
import F2436Rep1Block16
import F2436Rep1Block17
import F2436Rep1Block18
import F2436Rep1Block19
import F2436Rep1Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_2_3_4_2 : CutState := ⟨13,[9220,8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[290,1058]),(false,[322,8258]),(false,[140,2060]),(false,[532]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r1_0_2_3_4_2 : frontier 4 2 f2436_state_r1_0_2_3_4_2 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_4_2 : cutEval 4 f2436_state_r1_0_2_3_4_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_4_2]
  rfl
def f2436_state_r1_0_2_3_4_3 : CutState := ⟨13,[9232,8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[290,1058]),(false,[322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532]),(false,[292,1060]),(false,[324,2116,4164,8260]),(false,[]),(false,[1120])],1,11⟩
theorem f2436_children_r1_0_2_3_4_3 : frontier 4 2 f2436_state_r1_0_2_3_4_3 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_4_3 : cutEval 4 f2436_state_r1_0_2_3_4_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_4_3]
  rfl
def f2436_state_r1_0_2_3_4_4 : CutState := ⟨13,[8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_2_3_4_4 : frontier 4 1 f2436_state_r1_0_2_3_4_4 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_4_4 : cutEval 4 f2436_state_r1_0_2_3_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_4_4]
  rfl
def f2436_state_r1_0_2_3_4 : CutState := ⟨14,[8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_2_3_4 : frontier 4 1 f2436_state_r1_0_2_3_4 = [f2436_state_r1_0_2_3_4_0, f2436_state_r1_0_2_3_4_1, f2436_state_r1_0_2_3_4_2, f2436_state_r1_0_2_3_4_3, f2436_state_r1_0_2_3_4_4] := by decide +kernel
theorem f2436_done_r1_0_2_3_4 : cutEval 4 f2436_state_r1_0_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_4]
  simp [f2436_done_r1_0_2_3_4_0, f2436_done_r1_0_2_3_4_1, f2436_done_r1_0_2_3_4_2, f2436_done_r1_0_2_3_4_3, f2436_done_r1_0_2_3_4_4]
def f2436_state_r1_0_2_3_5 : CutState := ⟨14,[4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120])],3,11⟩
theorem f2436_children_r1_0_2_3_5 : frontier 4 1 f2436_state_r1_0_2_3_5 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_5 : cutEval 4 f2436_state_r1_0_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_5]
  rfl
def f2436_state_r1_0_2_3 : CutState := ⟨15,[4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120])],3,11⟩
theorem f2436_children_r1_0_2_3 : frontier 4 1 f2436_state_r1_0_2_3 = [f2436_state_r1_0_2_3_0, f2436_state_r1_0_2_3_1, f2436_state_r1_0_2_3_2, f2436_state_r1_0_2_3_3, f2436_state_r1_0_2_3_4, f2436_state_r1_0_2_3_5] := by decide +kernel
theorem f2436_done_r1_0_2_3 : cutEval 4 f2436_state_r1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3]
  simp [f2436_done_r1_0_2_3_0, f2436_done_r1_0_2_3_1, f2436_done_r1_0_2_3_2, f2436_done_r1_0_2_3_3, f2436_done_r1_0_2_3_4, f2436_done_r1_0_2_3_5]
def f2436_state_r1_0_2_4 : CutState := ⟨15,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r1_0_2_4 : frontier 4 1 f2436_state_r1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r1_0_2_4 : cutEval 4 f2436_state_r1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_4]
  rfl
def f2436_state_r1_0_2 : CutState := ⟨16,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r1_0_2 : frontier 4 1 f2436_state_r1_0_2 = [f2436_state_r1_0_2_0, f2436_state_r1_0_2_1, f2436_state_r1_0_2_2, f2436_state_r1_0_2_3, f2436_state_r1_0_2_4] := by decide +kernel
theorem f2436_done_r1_0_2 : cutEval 4 f2436_state_r1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2]
  simp [f2436_done_r1_0_2_0, f2436_done_r1_0_2_1, f2436_done_r1_0_2_2, f2436_done_r1_0_2_3, f2436_done_r1_0_2_4]
end ShanDenseSearch
