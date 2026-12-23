import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_0_2_0 : CutState := ⟨14,[8706,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_2_0 : frontier 4 5 f2436_state_r7_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_0 : cutEval 4 f2436_state_r7_1_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_0_2_0]
  rfl
def f2436_state_r7_1_0_2_1_0 : CutState := ⟨13,[9218,8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r7_1_0_2_1_0 : frontier 4 1 f2436_state_r7_1_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_1_0 : cutEval 4 f2436_state_r7_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_2_1_0]
  rfl
def f2436_state_r7_1_0_2_1_1 : CutState := ⟨13,[9224,8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_2_1_1 : frontier 4 4 f2436_state_r7_1_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_1_1 : cutEval 4 f2436_state_r7_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_0_2_1_1]
  rfl
def f2436_state_r7_1_0_2_1_2 : CutState := ⟨13,[9232,8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,529,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[530]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_2_1_2 : frontier 4 6 f2436_state_r7_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_1_2 : cutEval 4 f2436_state_r7_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_1_0_2_1_2]
  rfl
def f2436_state_r7_1_0_2_1_3 : CutState := ⟨13,[9248,8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r7_1_0_2_1_3 : frontier 4 6 f2436_state_r7_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_1_3 : cutEval 4 f2436_state_r7_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_1_0_2_1_3]
  rfl
def f2436_state_r7_1_0_2_1_4 : CutState := ⟨13,[8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_2_1_4 : frontier 4 1 f2436_state_r7_1_0_2_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_1_4 : cutEval 4 f2436_state_r7_1_0_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_2_1_4]
  rfl
def f2436_state_r7_1_0_2_1 : CutState := ⟨14,[8708,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6145,6148,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_2_1 : frontier 4 1 f2436_state_r7_1_0_2_1 = [f2436_state_r7_1_0_2_1_0, f2436_state_r7_1_0_2_1_1, f2436_state_r7_1_0_2_1_2, f2436_state_r7_1_0_2_1_3, f2436_state_r7_1_0_2_1_4] := by decide +kernel
theorem f2436_done_r7_1_0_2_1 : cutEval 4 f2436_state_r7_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_2_1]
  simp [f2436_done_r7_1_0_2_1_0, f2436_done_r7_1_0_2_1_1, f2436_done_r7_1_0_2_1_2, f2436_done_r7_1_0_2_1_3, f2436_done_r7_1_0_2_1_4]
def f2436_state_r7_1_0_2_2 : CutState := ⟨14,[8720,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6148,6160,6176]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r7_1_0_2_2 : frontier 4 4 f2436_state_r7_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_0_2_2 : cutEval 4 f2436_state_r7_1_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_0_2_2]
  rfl
end ShanDenseSearch
