import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_4_0_1_1 : CutState := ⟨12,[10244,6160,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[290,2082]),(false,[322,8258]),(false,[140,268,524,1036,4108]),(false,[532,1044]),(false,[164,292]),(false,[196,324]),(false,[592,1104]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r0_0_3_4_0_1_1 : frontier 4 4 f2436_state_r0_0_3_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_1_1 : cutEval 4 f2436_state_r0_0_3_4_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_4_0_1_1]
  rfl
def f2436_state_r0_0_3_4_0_1_2 : CutState := ⟨12,[10248,6160,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,4106]),(false,[530,1042]),(false,[162,290,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,4108]),(false,[532,1044]),(false,[164,292,2084]),(false,[196,324,8260]),(false,[]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_3_4_0_1_2 : frontier 4 5 f2436_state_r0_0_3_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_1_2 : cutEval 4 f2436_state_r0_0_3_4_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_4_0_1_2]
  rfl
def f2436_state_r0_0_3_4_0_1_3 : CutState := ⟨12,[6160,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_3_4_0_1_3 : frontier 4 1 f2436_state_r0_0_3_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_1_3 : cutEval 4 f2436_state_r0_0_3_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_0_1_3]
  rfl
def f2436_state_r0_0_3_4_0_1 : CutState := ⟨13,[6160,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_3_4_0_1 : frontier 4 1 f2436_state_r0_0_3_4_0_1 = [f2436_state_r0_0_3_4_0_1_0, f2436_state_r0_0_3_4_0_1_1, f2436_state_r0_0_3_4_0_1_2, f2436_state_r0_0_3_4_0_1_3] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_1 : cutEval 4 f2436_state_r0_0_3_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_0_1]
  simp [f2436_done_r0_0_3_4_0_1_0, f2436_done_r0_0_3_4_0_1_1, f2436_done_r0_0_3_4_0_1_2, f2436_done_r0_0_3_4_0_1_3]
def f2436_state_r0_0_3_4_0_2 : CutState := ⟨13,[6176,9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,529,4113]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_3_4_0_2 : frontier 4 4 f2436_state_r0_0_3_4_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_2 : cutEval 4 f2436_state_r0_0_3_4_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_4_0_2]
  rfl
def f2436_state_r0_0_3_4_0_3 : CutState := ⟨13,[9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_0_3_4_0_3 : frontier 4 1 f2436_state_r0_0_3_4_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_0_3 : cutEval 4 f2436_state_r0_0_3_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_0_3]
  rfl
def f2436_state_r0_0_3_4_0 : CutState := ⟨14,[9217,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10248]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_0_3_4_0 : frontier 4 1 f2436_state_r0_0_3_4_0 = [f2436_state_r0_0_3_4_0_0, f2436_state_r0_0_3_4_0_1, f2436_state_r0_0_3_4_0_2, f2436_state_r0_0_3_4_0_3] := by decide +kernel
theorem f2436_done_r0_0_3_4_0 : cutEval 4 f2436_state_r0_0_3_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_4_0]
  simp [f2436_done_r0_0_3_4_0_0, f2436_done_r0_0_3_4_0_1, f2436_done_r0_0_3_4_0_2, f2436_done_r0_0_3_4_0_3]
def f2436_state_r0_0_3_4_1 : CutState := ⟨14,[9218,8736,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[162,290,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[164,292,1060]),(false,[324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_0_3_4_1 : frontier 4 4 f2436_state_r0_0_3_4_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_4_1 : cutEval 4 f2436_state_r0_0_3_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_4_1]
  rfl
end ShanDenseSearch
