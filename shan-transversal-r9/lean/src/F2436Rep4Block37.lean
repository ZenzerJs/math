import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block36
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_0_1_2_4 : CutState := ⟨13,[8720,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_1_0_1_2_4 : frontier 4 1 f2436_state_r4_1_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_2_4 : cutEval 4 f2436_state_r4_1_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_2_4]
  rfl
def f2436_state_r4_1_0_1_2 : CutState := ⟨14,[8720,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6148,6160,6176]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_1_0_1_2 : frontier 4 1 f2436_state_r4_1_0_1_2 = [f2436_state_r4_1_0_1_2_0, f2436_state_r4_1_0_1_2_1, f2436_state_r4_1_0_1_2_2, f2436_state_r4_1_0_1_2_3, f2436_state_r4_1_0_1_2_4] := by decide +kernel
theorem f2436_done_r4_1_0_1_2 : cutEval 4 f2436_state_r4_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_2]
  simp [f2436_done_r4_1_0_1_2_0, f2436_done_r4_1_0_1_2_1, f2436_done_r4_1_0_1_2_2, f2436_done_r4_1_0_1_2_3, f2436_done_r4_1_0_1_2_4]
def f2436_state_r4_1_0_1_3_0 : CutState := ⟨13,[9218,8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138]),(false,[530]),(false,[162,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_0_1_3_0 : frontier 4 1 f2436_state_r4_1_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_3_0 : cutEval 4 f2436_state_r4_1_0_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_3_0]
  rfl
def f2436_state_r4_1_0_1_3_1 : CutState := ⟨13,[9220,8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[529,1041,2065,4113]),(false,[1057,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,268,2060]),(false,[]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_0_1_3_1 : frontier 4 2 f2436_state_r4_1_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_3_1 : cutEval 4 f2436_state_r4_1_0_1_3_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_1_0_1_3_1]
  rfl
def f2436_state_r4_1_0_1_3_2 : CutState := ⟨13,[9224,8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,2060]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_1_0_1_3_2 : frontier 4 5 f2436_state_r4_1_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_3_2 : cutEval 4 f2436_state_r4_1_0_1_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_1_0_1_3_2]
  rfl
def f2436_state_r4_1_0_1_3_3 : CutState := ⟨13,[9232,8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,529,2065,4113]),(false,[1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[292]),(false,[324,2116,8260]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r4_1_0_1_3_3 : frontier 4 3 f2436_state_r4_1_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_3_3 : cutEval 4 f2436_state_r4_1_0_1_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_0_1_3_3]
  rfl
def f2436_state_r4_1_0_1_3_4 : CutState := ⟨13,[8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_1_3_4 : frontier 4 1 f2436_state_r4_1_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_3_4 : cutEval 4 f2436_state_r4_1_0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_3_4]
  rfl
def f2436_state_r4_1_0_1_3 : CutState := ⟨14,[8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_1_3 : frontier 4 1 f2436_state_r4_1_0_1_3 = [f2436_state_r4_1_0_1_3_0, f2436_state_r4_1_0_1_3_1, f2436_state_r4_1_0_1_3_2, f2436_state_r4_1_0_1_3_3, f2436_state_r4_1_0_1_3_4] := by decide +kernel
theorem f2436_done_r4_1_0_1_3 : cutEval 4 f2436_state_r4_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_3]
  simp [f2436_done_r4_1_0_1_3_0, f2436_done_r4_1_0_1_3_1, f2436_done_r4_1_0_1_3_2, f2436_done_r4_1_0_1_3_3, f2436_done_r4_1_0_1_3_4]
end ShanDenseSearch
