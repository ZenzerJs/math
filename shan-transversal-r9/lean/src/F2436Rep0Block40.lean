import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block38
import F2436Rep0Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_3_0 : CutState := ⟨14,[9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r0_0_3_3_0 : frontier 4 1 f2436_state_r0_0_3_3_0 = [f2436_state_r0_0_3_3_0_0, f2436_state_r0_0_3_3_0_1, f2436_state_r0_0_3_3_0_2, f2436_state_r0_0_3_3_0_3] := by decide +kernel
theorem f2436_done_r0_0_3_3_0 : cutEval 4 f2436_state_r0_0_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0]
  simp [f2436_done_r0_0_3_3_0_0, f2436_done_r0_0_3_3_0_1, f2436_done_r0_0_3_3_0_2, f2436_done_r0_0_3_3_0_3]
def f2436_state_r0_0_3_3_1 : CutState := ⟨14,[9218,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,530,2066,4114]),(false,[162,290,2082]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r0_0_3_3_1 : frontier 4 5 f2436_state_r0_0_3_3_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_1 : cutEval 4 f2436_state_r0_0_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_3_1]
  rfl
def f2436_state_r0_0_3_3_2 : CutState := ⟨14,[9220,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042]),(false,[162,290,1058,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[148,532,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r0_0_3_3_2 : frontier 4 5 f2436_state_r0_0_3_3_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_2 : cutEval 4 f2436_state_r0_0_3_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_3_2]
  rfl
def f2436_state_r0_0_3_3_3 : CutState := ⟨14,[9248,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244]),(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042]),(false,[162,290,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044]),(false,[164,292,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[])],2,11⟩
theorem f2436_children_r0_0_3_3_3 : frontier 4 2 f2436_state_r0_0_3_3_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_3 : cutEval 4 f2436_state_r0_0_3_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_3_3_3]
  rfl
def f2436_state_r0_0_3_3_4 : CutState := ⟨14,[8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[1120,8288])],3,11⟩
theorem f2436_children_r0_0_3_3_4 : frontier 4 1 f2436_state_r0_0_3_3_4 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_4 : cutEval 4 f2436_state_r0_0_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_4]
  rfl
def f2436_state_r0_0_3_3 : CutState := ⟨15,[8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[1120,8288])],3,11⟩
theorem f2436_children_r0_0_3_3 : frontier 4 1 f2436_state_r0_0_3_3 = [f2436_state_r0_0_3_3_0, f2436_state_r0_0_3_3_1, f2436_state_r0_0_3_3_2, f2436_state_r0_0_3_3_3, f2436_state_r0_0_3_3_4] := by decide +kernel
theorem f2436_done_r0_0_3_3 : cutEval 4 f2436_state_r0_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3]
  simp [f2436_done_r0_0_3_3_0, f2436_done_r0_0_3_3_1, f2436_done_r0_0_3_3_2, f2436_done_r0_0_3_3_3, f2436_done_r0_0_3_3_4]
def f2436_state_r0_0_3_4_0_0 : CutState := ⟨13,[6152,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592]),(false,[352,2144])],1,11⟩
theorem f2436_children_r0_0_3_4_0_0 : frontier 4 5 f2436_state_r0_0_3_4_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_0 : cutEval 4 f2436_state_r0_0_3_4_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_4_0_0]
  rfl
def f2436_state_r0_0_3_4_0_1_0 : CutState := ⟨12,[10242,6160,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,4106]),(false,[530,1042]),(false,[162,290]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[292,2084]),(false,[324,8260]),(false,[592,1104]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r0_0_3_4_0_1_0 : frontier 4 5 f2436_state_r0_0_3_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_1_0 : cutEval 4 f2436_state_r0_0_3_4_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_4_0_1_0]
  rfl
end ShanDenseSearch
