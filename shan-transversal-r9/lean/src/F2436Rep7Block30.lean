import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block29
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_2_3_2 : CutState := ⟨13,[9220,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268,4108]),(false,[532]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_3_2 : frontier 4 3 f2436_state_r7_0_3_2_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_2 : cutEval 4 f2436_state_r7_0_3_2_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_3_2_3_2]
  rfl
def f2436_state_r7_0_3_2_3_3_0 : CutState := ⟨12,[6146,9224,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266]),(false,[530,1042]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,4108]),(false,[532]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r7_0_3_2_3_3_0 : frontier 4 4 f2436_state_r7_0_3_2_3_3_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_3_0 : cutEval 4 f2436_state_r7_0_3_2_3_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_2_3_3_0]
  rfl
def f2436_state_r7_0_3_2_3_3_1 : CutState := ⟨12,[6148,9224,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[532,1044]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r7_0_3_2_3_3_1 : frontier 4 5 f2436_state_r7_0_3_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_3_1 : cutEval 4 f2436_state_r7_0_3_2_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_2_3_3_1]
  rfl
def f2436_state_r7_0_3_2_3_3_2 : CutState := ⟨12,[9224,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_3_2_3_3_2 : frontier 4 1 f2436_state_r7_0_3_2_3_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_3_2 : cutEval 4 f2436_state_r7_0_3_2_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_3_3_2]
  rfl
def f2436_state_r7_0_3_2_3_3 : CutState := ⟨13,[9224,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_3_2_3_3 : frontier 4 1 f2436_state_r7_0_3_2_3_3 = [f2436_state_r7_0_3_2_3_3_0, f2436_state_r7_0_3_2_3_3_1, f2436_state_r7_0_3_2_3_3_2] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_3 : cutEval 4 f2436_state_r7_0_3_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_3_3]
  simp [f2436_done_r7_0_3_2_3_3_0, f2436_done_r7_0_3_2_3_3_1, f2436_done_r7_0_3_2_3_3_2]
def f2436_state_r7_0_3_2_3_4 : CutState := ⟨13,[8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_3_4 : frontier 4 1 f2436_state_r7_0_3_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_3_4 : cutEval 4 f2436_state_r7_0_3_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_3_4]
  rfl
def f2436_state_r7_0_3_2_3 : CutState := ⟨14,[8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_3 : frontier 4 1 f2436_state_r7_0_3_2_3 = [f2436_state_r7_0_3_2_3_0, f2436_state_r7_0_3_2_3_1, f2436_state_r7_0_3_2_3_2, f2436_state_r7_0_3_2_3_3, f2436_state_r7_0_3_2_3_4] := by decide +kernel
theorem f2436_done_r7_0_3_2_3 : cutEval 4 f2436_state_r7_0_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_3]
  simp [f2436_done_r7_0_3_2_3_0, f2436_done_r7_0_3_2_3_1, f2436_done_r7_0_3_2_3_2, f2436_done_r7_0_3_2_3_3, f2436_done_r7_0_3_2_3_4]
def f2436_state_r7_0_3_2_4 : CutState := ⟨14,[2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r7_0_3_2_4 : frontier 4 1 f2436_state_r7_0_3_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_4 : cutEval 4 f2436_state_r7_0_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_4]
  rfl
end ShanDenseSearch
