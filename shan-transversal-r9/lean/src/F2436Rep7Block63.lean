import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block62
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_0_3_1_4 : CutState := ⟨13,[8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_3_1_4 : frontier 4 1 f2436_state_r7_1_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_1_4 : cutEval 4 f2436_state_r7_1_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_3_1_4]
  rfl
def f2436_state_r7_1_0_3_1 : CutState := ⟨14,[8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6145,6148,6152,6176]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_3_1 : frontier 4 1 f2436_state_r7_1_0_3_1 = [f2436_state_r7_1_0_3_1_0, f2436_state_r7_1_0_3_1_1, f2436_state_r7_1_0_3_1_2, f2436_state_r7_1_0_3_1_3, f2436_state_r7_1_0_3_1_4] := by decide +kernel
theorem f2436_done_r7_1_0_3_1 : cutEval 4 f2436_state_r7_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_3_1]
  simp [f2436_done_r7_1_0_3_1_0, f2436_done_r7_1_0_3_1_1, f2436_done_r7_1_0_3_1_2, f2436_done_r7_1_0_3_1_3, f2436_done_r7_1_0_3_1_4]
def f2436_state_r7_1_0_3_2_0 : CutState := ⟨13,[9218,8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[146,4114]),(false,[546,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_3_2_0 : frontier 4 2 f2436_state_r7_1_0_3_2_0 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_2_0 : cutEval 4 f2436_state_r7_1_0_3_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_1_0_3_2_0]
  rfl
def f2436_state_r7_1_0_3_2_1 : CutState := ⟨13,[9220,8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[194,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_3_2_1 : frontier 4 3 f2436_state_r7_1_0_3_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_2_1 : cutEval 4 f2436_state_r7_1_0_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_0_3_2_1]
  rfl
def f2436_state_r7_1_0_3_2_2 : CutState := ⟨13,[9232,8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,4114]),(false,[546]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_3_2_2 : frontier 4 1 f2436_state_r7_1_0_3_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_2_2 : cutEval 4 f2436_state_r7_1_0_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_3_2_2]
  rfl
def f2436_state_r7_1_0_3_2_3 : CutState := ⟨13,[9248,8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,1041,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_3_2_3 : frontier 4 5 f2436_state_r7_1_0_3_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_2_3 : cutEval 4 f2436_state_r7_1_0_3_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_0_3_2_3]
  rfl
def f2436_state_r7_1_0_3_2_4 : CutState := ⟨13,[8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r7_1_0_3_2_4 : frontier 4 1 f2436_state_r7_1_0_3_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_0_3_2_4 : cutEval 4 f2436_state_r7_1_0_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_3_2_4]
  rfl
def f2436_state_r7_1_0_3_2 : CutState := ⟨14,[8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r7_1_0_3_2 : frontier 4 1 f2436_state_r7_1_0_3_2 = [f2436_state_r7_1_0_3_2_0, f2436_state_r7_1_0_3_2_1, f2436_state_r7_1_0_3_2_2, f2436_state_r7_1_0_3_2_3, f2436_state_r7_1_0_3_2_4] := by decide +kernel
theorem f2436_done_r7_1_0_3_2 : cutEval 4 f2436_state_r7_1_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_3_2]
  simp [f2436_done_r7_1_0_3_2_0, f2436_done_r7_1_0_3_2_1, f2436_done_r7_1_0_3_2_2, f2436_done_r7_1_0_3_2_3, f2436_done_r7_1_0_3_2_4]
end ShanDenseSearch
