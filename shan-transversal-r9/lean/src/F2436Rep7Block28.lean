import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block27
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_2_1_4 : CutState := ⟨13,[8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_1_4 : frontier 4 1 f2436_state_r7_0_3_2_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_1_4 : cutEval 4 f2436_state_r7_0_3_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_1_4]
  rfl
def f2436_state_r7_0_3_2_1 : CutState := ⟨14,[8706,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_1 : frontier 4 1 f2436_state_r7_0_3_2_1 = [f2436_state_r7_0_3_2_1_0, f2436_state_r7_0_3_2_1_1, f2436_state_r7_0_3_2_1_2, f2436_state_r7_0_3_2_1_3, f2436_state_r7_0_3_2_1_4] := by decide +kernel
theorem f2436_done_r7_0_3_2_1 : cutEval 4 f2436_state_r7_0_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_1]
  simp [f2436_done_r7_0_3_2_1_0, f2436_done_r7_0_3_2_1_1, f2436_done_r7_0_3_2_1_2, f2436_done_r7_0_3_2_1_3, f2436_done_r7_0_3_2_1_4]
def f2436_state_r7_0_3_2_2_0 : CutState := ⟨13,[9217,8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_2_0 : frontier 4 5 f2436_state_r7_0_3_2_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_2_0 : cutEval 4 f2436_state_r7_0_3_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_3_2_2_0]
  rfl
def f2436_state_r7_0_3_2_2_1 : CutState := ⟨13,[9218,8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,4108]),(false,[148,1044]),(false,[164,292,1060]),(false,[324]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_2_1 : frontier 4 1 f2436_state_r7_0_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_2_1 : cutEval 4 f2436_state_r7_0_3_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_2_1]
  rfl
def f2436_state_r7_0_3_2_2_2 : CutState := ⟨13,[9224,8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,4108]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_3_2_2_2 : frontier 4 6 f2436_state_r7_0_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_2_2 : cutEval 4 f2436_state_r7_0_3_2_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_3_2_2_2]
  rfl
def f2436_state_r7_0_3_2_2_3 : CutState := ⟨13,[9248,8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r7_0_3_2_2_3 : frontier 4 2 f2436_state_r7_0_3_2_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_2_3 : cutEval 4 f2436_state_r7_0_3_2_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_3_2_2_3]
  rfl
def f2436_state_r7_0_3_2_2_4 : CutState := ⟨13,[8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_2_4 : frontier 4 1 f2436_state_r7_0_3_2_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_3_2_2_4 : cutEval 4 f2436_state_r7_0_3_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_2_4]
  rfl
def f2436_state_r7_0_3_2_2 : CutState := ⟨14,[8708,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r7_0_3_2_2 : frontier 4 1 f2436_state_r7_0_3_2_2 = [f2436_state_r7_0_3_2_2_0, f2436_state_r7_0_3_2_2_1, f2436_state_r7_0_3_2_2_2, f2436_state_r7_0_3_2_2_3, f2436_state_r7_0_3_2_2_4] := by decide +kernel
theorem f2436_done_r7_0_3_2_2 : cutEval 4 f2436_state_r7_0_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_2_2]
  simp [f2436_done_r7_0_3_2_2_0, f2436_done_r7_0_3_2_2_1, f2436_done_r7_0_3_2_2_2, f2436_done_r7_0_3_2_2_3, f2436_done_r7_0_3_2_2_4]
end ShanDenseSearch
