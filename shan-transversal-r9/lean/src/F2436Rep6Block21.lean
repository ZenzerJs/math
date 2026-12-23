import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_4_0_0_2 : CutState := ⟨12,[6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196,324,8260]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r6_0_2_4_0_0_2 : frontier 4 1 f2436_state_r6_0_2_4_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0_2 : cutEval 4 f2436_state_r6_0_2_4_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_0_0_2]
  rfl
def f2436_state_r6_0_2_4_0_0 : CutState := ⟨13,[6160,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196,324,8260]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r6_0_2_4_0_0 : frontier 4 1 f2436_state_r6_0_2_4_0_0 = [f2436_state_r6_0_2_4_0_0_0, f2436_state_r6_0_2_4_0_0_1, f2436_state_r6_0_2_4_0_0_2] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_0 : cutEval 4 f2436_state_r6_0_2_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_0_0]
  simp [f2436_done_r6_0_2_4_0_0_0, f2436_done_r6_0_2_4_0_0_1, f2436_done_r6_0_2_4_0_0_2]
def f2436_state_r6_0_2_4_0_1 : CutState := ⟨13,[6176,9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[530]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r6_0_2_4_0_1 : frontier 4 2 f2436_state_r6_0_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_1 : cutEval 4 f2436_state_r6_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_2_4_0_1]
  rfl
def f2436_state_r6_0_2_4_0_2 : CutState := ⟨13,[9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,8260]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_4_0_2 : frontier 4 1 f2436_state_r6_0_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_0_2 : cutEval 4 f2436_state_r6_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_0_2]
  rfl
def f2436_state_r6_0_2_4_0 : CutState := ⟨14,[9217,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,8260]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_4_0 : frontier 4 1 f2436_state_r6_0_2_4_0 = [f2436_state_r6_0_2_4_0_0, f2436_state_r6_0_2_4_0_1, f2436_state_r6_0_2_4_0_2] := by decide +kernel
theorem f2436_done_r6_0_2_4_0 : cutEval 4 f2436_state_r6_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_4_0]
  simp [f2436_done_r6_0_2_4_0_0, f2436_done_r6_0_2_4_0_1, f2436_done_r6_0_2_4_0_2]
def f2436_state_r6_0_2_4_1 : CutState := ⟨14,[9218,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_4_1 : frontier 4 3 f2436_state_r6_0_2_4_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_1 : cutEval 4 f2436_state_r6_0_2_4_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_4_1]
  rfl
def f2436_state_r6_0_2_4_2 : CutState := ⟨14,[9220,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268,4108]),(false,[532]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_4_2 : frontier 4 3 f2436_state_r6_0_2_4_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_2 : cutEval 4 f2436_state_r6_0_2_4_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_4_2]
  rfl
def f2436_state_r6_0_2_4_3_0 : CutState := ⟨13,[6146,9224,8736,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266]),(false,[530,1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,4108]),(false,[532]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r6_0_2_4_3_0 : frontier 4 5 f2436_state_r6_0_2_4_3_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_4_3_0 : cutEval 4 f2436_state_r6_0_2_4_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_4_3_0]
  rfl
end ShanDenseSearch
