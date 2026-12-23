import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block13
import F2436Rep6Block15
import F2436Rep6Block17
import F2436Rep6Block20
import F2436Rep6Block21
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_4_3_1 : CutState := ⟨13,[6148,9224,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[532,1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r6_0_2_4_3_1 : frontier 4 5 f2436_state_r6_0_2_4_3_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_3_1 : cutEval 4 f2436_state_r6_0_2_4_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_4_3_1]
  rfl
def f2436_state_r6_0_2_4_3_2 : CutState := ⟨13,[9224,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],2,11⟩
theorem f2436_children_r6_0_2_4_3_2 : frontier 4 1 f2436_state_r6_0_2_4_3_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_3_2 : cutEval 4 f2436_state_r6_0_2_4_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_3_2]
  rfl
def f2436_state_r6_0_2_4_3 : CutState := ⟨14,[9224,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],2,11⟩
theorem f2436_children_r6_0_2_4_3 : frontier 4 1 f2436_state_r6_0_2_4_3 = [f2436_state_r6_0_2_4_3_0, f2436_state_r6_0_2_4_3_1, f2436_state_r6_0_2_4_3_2] := by decide +kernel
theorem f2436_done_r6_0_2_4_3 : cutEval 4 f2436_state_r6_0_2_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_3]
  simp [f2436_done_r6_0_2_4_3_0, f2436_done_r6_0_2_4_3_1, f2436_done_r6_0_2_4_3_2]
def f2436_state_r6_0_2_4_4 : CutState := ⟨14,[9232,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530]),(false,[162,290,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[532]),(false,[164,292,1060]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],2,11⟩
theorem f2436_children_r6_0_2_4_4 : frontier 4 3 f2436_state_r6_0_2_4_4 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_4 : cutEval 4 f2436_state_r6_0_2_4_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_4_4]
  rfl
def f2436_state_r6_0_2_4_5 : CutState := ⟨14,[8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[2144,4192])],3,11⟩
theorem f2436_children_r6_0_2_4_5 : frontier 4 1 f2436_state_r6_0_2_4_5 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_5 : cutEval 4 f2436_state_r6_0_2_4_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_5]
  rfl
def f2436_state_r6_0_2_4 : CutState := ⟨15,[8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[2144,4192])],3,11⟩
theorem f2436_children_r6_0_2_4 : frontier 4 1 f2436_state_r6_0_2_4 = [f2436_state_r6_0_2_4_0, f2436_state_r6_0_2_4_1, f2436_state_r6_0_2_4_2, f2436_state_r6_0_2_4_3, f2436_state_r6_0_2_4_4, f2436_state_r6_0_2_4_5] := by decide +kernel
theorem f2436_done_r6_0_2_4 : cutEval 4 f2436_state_r6_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4]
  simp [f2436_done_r6_0_2_4_0, f2436_done_r6_0_2_4_1, f2436_done_r6_0_2_4_2, f2436_done_r6_0_2_4_3, f2436_done_r6_0_2_4_4, f2436_done_r6_0_2_4_5]
def f2436_state_r6_0_2_5 : CutState := ⟨15,[2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],4,11⟩
theorem f2436_children_r6_0_2_5 : frontier 4 1 f2436_state_r6_0_2_5 = [] := by decide +kernel
theorem f2436_done_r6_0_2_5 : cutEval 4 f2436_state_r6_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_5]
  rfl
def f2436_state_r6_0_2 : CutState := ⟨16,[2568,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],4,11⟩
theorem f2436_children_r6_0_2 : frontier 4 1 f2436_state_r6_0_2 = [f2436_state_r6_0_2_0, f2436_state_r6_0_2_1, f2436_state_r6_0_2_2, f2436_state_r6_0_2_3, f2436_state_r6_0_2_4, f2436_state_r6_0_2_5] := by decide +kernel
theorem f2436_done_r6_0_2 : cutEval 4 f2436_state_r6_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2]
  simp [f2436_done_r6_0_2_0, f2436_done_r6_0_2_1, f2436_done_r6_0_2_2, f2436_done_r6_0_2_3, f2436_done_r6_0_2_4, f2436_done_r6_0_2_5]
end ShanDenseSearch
