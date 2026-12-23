import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_4_2 : CutState := ⟨14,[9220,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058]),(false,[322,8258]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_0_3_4_2 : frontier 4 4 f2436_state_r0_0_3_4_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_2 : cutEval 4 f2436_state_r0_0_3_4_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_4_2]
  rfl
def f2436_state_r0_0_3_4_3_0 : CutState := ⟨13,[6146,9224,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[530,1042]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[292,2084]),(false,[196,324,2116,4164]),(false,[592,1104]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_3_4_3_0 : frontier 4 5 f2436_state_r0_0_3_4_3_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_3_0 : cutEval 4 f2436_state_r0_0_3_4_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_4_3_0]
  rfl
def f2436_state_r0_0_3_4_3_1 : CutState := ⟨13,[6148,9224,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,268,524]),(false,[532,1044]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_3_4_3_1 : frontier 4 5 f2436_state_r0_0_3_4_3_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_3_1 : cutEval 4 f2436_state_r0_0_3_4_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_4_3_1]
  rfl
def f2436_state_r0_0_3_4_3_2 : CutState := ⟨13,[6152,9224,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[352])],1,11⟩
theorem f2436_children_r0_0_3_4_3_2 : frontier 4 2 f2436_state_r0_0_3_4_3_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_3_2 : cutEval 4 f2436_state_r0_0_3_4_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_3_4_3_2]
  rfl
def f2436_state_r0_0_3_4_3_3 : CutState := ⟨13,[9224,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_0_3_4_3_3 : frontier 4 1 f2436_state_r0_0_3_4_3_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_3_3 : cutEval 4 f2436_state_r0_0_3_4_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_3_3]
  rfl
def f2436_state_r0_0_3_4_3 : CutState := ⟨14,[9224,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_0_3_4_3 : frontier 4 1 f2436_state_r0_0_3_4_3 = [f2436_state_r0_0_3_4_3_0, f2436_state_r0_0_3_4_3_1, f2436_state_r0_0_3_4_3_2, f2436_state_r0_0_3_4_3_3] := by decide +kernel
theorem f2436_done_r0_0_3_4_3 : cutEval 4 f2436_state_r0_0_3_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_3]
  simp [f2436_done_r0_0_3_4_3_0, f2436_done_r0_0_3_4_3_1, f2436_done_r0_0_3_4_3_2, f2436_done_r0_0_3_4_3_3]
def f2436_state_r0_0_3_4_4 : CutState := ⟨14,[8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],3,11⟩
theorem f2436_children_r0_0_3_4_4 : frontier 4 1 f2436_state_r0_0_3_4_4 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_4 : cutEval 4 f2436_state_r0_0_3_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_4]
  rfl
def f2436_state_r0_0_3_4 : CutState := ⟨15,[8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],3,11⟩
theorem f2436_children_r0_0_3_4 : frontier 4 1 f2436_state_r0_0_3_4 = [f2436_state_r0_0_3_4_0, f2436_state_r0_0_3_4_1, f2436_state_r0_0_3_4_2, f2436_state_r0_0_3_4_3, f2436_state_r0_0_3_4_4] := by decide +kernel
theorem f2436_done_r0_0_3_4 : cutEval 4 f2436_state_r0_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4]
  simp [f2436_done_r0_0_3_4_0, f2436_done_r0_0_3_4_1, f2436_done_r0_0_3_4_2, f2436_done_r0_0_3_4_3, f2436_done_r0_0_3_4_4]
end ShanDenseSearch
