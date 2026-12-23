import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_0_3_1_0 : CutState := ⟨13,[6145,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r12_1_0_3_1_0 : frontier 4 6 f2436_state_r12_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_1_0 : cutEval 4 f2436_state_r12_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_1_0_3_1_0]
  rfl
def f2436_state_r12_1_0_3_1_1 : CutState := ⟨13,[6148,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,8212]),(false,[]),(false,[196,324,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r12_1_0_3_1_1 : frontier 4 1 f2436_state_r12_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_1_1 : cutEval 4 f2436_state_r12_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_3_1_1]
  rfl
def f2436_state_r12_1_0_3_1_2 : CutState := ⟨13,[6176,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,545,1057]),(false,[138,1034,8202]),(false,[146,4114]),(false,[546]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116]),(false,[]),(false,[196,324,2116,8260]),(false,[208,4176]),(false,[608])],1,11⟩
theorem f2436_children_r12_1_0_3_1_2 : frontier 4 2 f2436_state_r12_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_1_2 : cutEval 4 f2436_state_r12_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_0_3_1_2]
  rfl
def f2436_state_r12_1_0_3_1_3 : CutState := ⟨13,[4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r12_1_0_3_1_3 : frontier 4 1 f2436_state_r12_1_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_1_3 : cutEval 4 f2436_state_r12_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_3_1_3]
  rfl
def f2436_state_r12_1_0_3_1 : CutState := ⟨14,[4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r12_1_0_3_1 : frontier 4 1 f2436_state_r12_1_0_3_1 = [f2436_state_r12_1_0_3_1_0, f2436_state_r12_1_0_3_1_1, f2436_state_r12_1_0_3_1_2, f2436_state_r12_1_0_3_1_3] := by decide +kernel
theorem f2436_done_r12_1_0_3_1 : cutEval 4 f2436_state_r12_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_3_1]
  simp [f2436_done_r12_1_0_3_1_0, f2436_done_r12_1_0_3_1_1, f2436_done_r12_1_0_3_1_2, f2436_done_r12_1_0_3_1_3]
def f2436_state_r12_1_0_3_2 : CutState := ⟨14,[4640,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r12_1_0_3_2 : frontier 4 3 f2436_state_r12_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_2 : cutEval 4 f2436_state_r12_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_0_3_2]
  rfl
def f2436_state_r12_1_0_3_3 : CutState := ⟨14,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_1_0_3_3 : frontier 4 1 f2436_state_r12_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_3 : cutEval 4 f2436_state_r12_1_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_3_3]
  rfl
def f2436_state_r12_1_0_3 : CutState := ⟨15,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4640]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_1_0_3 : frontier 4 1 f2436_state_r12_1_0_3 = [f2436_state_r12_1_0_3_0, f2436_state_r12_1_0_3_1, f2436_state_r12_1_0_3_2, f2436_state_r12_1_0_3_3] := by decide +kernel
theorem f2436_done_r12_1_0_3 : cutEval 4 f2436_state_r12_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_3]
  simp [f2436_done_r12_1_0_3_0, f2436_done_r12_1_0_3_1, f2436_done_r12_1_0_3_2, f2436_done_r12_1_0_3_3]
end ShanDenseSearch
