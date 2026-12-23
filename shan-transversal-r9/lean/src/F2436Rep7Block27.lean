import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block25
import F2436Rep7Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_1_3 : CutState := ⟨14,[8736,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[164,292,1060]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r7_0_3_1_3 : frontier 4 1 f2436_state_r7_0_3_1_3 = [f2436_state_r7_0_3_1_3_0, f2436_state_r7_0_3_1_3_1, f2436_state_r7_0_3_1_3_2, f2436_state_r7_0_3_1_3_3, f2436_state_r7_0_3_1_3_4] := by decide +kernel
theorem f2436_done_r7_0_3_1_3 : cutEval 4 f2436_state_r7_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_3]
  simp [f2436_done_r7_0_3_1_3_0, f2436_done_r7_0_3_1_3_1, f2436_done_r7_0_3_1_3_2, f2436_done_r7_0_3_1_3_3, f2436_done_r7_0_3_1_3_4]
def f2436_state_r7_0_3_1_4 : CutState := ⟨14,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r7_0_3_1_4 : frontier 4 1 f2436_state_r7_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_1_4 : cutEval 4 f2436_state_r7_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1_4]
  rfl
def f2436_state_r7_0_3_1 : CutState := ⟨15,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r7_0_3_1 : frontier 4 1 f2436_state_r7_0_3_1 = [f2436_state_r7_0_3_1_0, f2436_state_r7_0_3_1_1, f2436_state_r7_0_3_1_2, f2436_state_r7_0_3_1_3, f2436_state_r7_0_3_1_4] := by decide +kernel
theorem f2436_done_r7_0_3_1 : cutEval 4 f2436_state_r7_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_1]
  simp [f2436_done_r7_0_3_1_0, f2436_done_r7_0_3_1_1, f2436_done_r7_0_3_1_2, f2436_done_r7_0_3_1_3, f2436_done_r7_0_3_1_4]
def f2436_state_r7_0_3_2_0 : CutState := ⟨14,[8705,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_0 : frontier 4 3 f2436_state_r7_0_3_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_0 : cutEval 4 f2436_state_r7_0_3_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_3_2_0]
  rfl
def f2436_state_r7_0_3_2_1_0 : CutState := ⟨13,[9217,8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_1_0 : frontier 4 5 f2436_state_r7_0_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_1_0 : cutEval 4 f2436_state_r7_0_3_2_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_2_1_0]
  rfl
def f2436_state_r7_0_3_2_1_1 : CutState := ⟨13,[9220,8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290,1058]),(false,[322]),(false,[140,268,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_1_1 : frontier 4 1 f2436_state_r7_0_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_1_1 : cutEval 4 f2436_state_r7_0_3_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_1_1]
  rfl
def f2436_state_r7_0_3_2_1_2 : CutState := ⟨13,[9224,8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,4108]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_3_2_1_2 : frontier 4 5 f2436_state_r7_0_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_1_2 : cutEval 4 f2436_state_r7_0_3_2_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_2_1_2]
  rfl
def f2436_state_r7_0_3_2_1_3 : CutState := ⟨13,[9248,8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,1042]),(false,[162,290,2082]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[]),(false,[8260]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_1_3 : frontier 4 2 f2436_state_r7_0_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_1_3 : cutEval 4 f2436_state_r7_0_3_2_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_3_2_1_3]
  rfl
end ShanDenseSearch
