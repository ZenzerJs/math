import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_3_0_4 : CutState := ⟨14,[9248,8705,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10244,10248]),(false,[145,273,1041,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[276,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_3_0_4 : frontier 4 6 f2436_state_r6_1_3_0_4 = [] := by decide +kernel
theorem f2436_done_r6_1_3_0_4 : cutEval 4 f2436_state_r6_1_3_0_4 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_1_3_0_4]
  rfl
def f2436_state_r6_1_3_0_5 : CutState := ⟨14,[8705,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_0_5 : frontier 4 1 f2436_state_r6_1_3_0_5 = [] := by decide +kernel
theorem f2436_done_r6_1_3_0_5 : cutEval 4 f2436_state_r6_1_3_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_0_5]
  rfl
def f2436_state_r6_1_3_0 : CutState := ⟨15,[8705,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_0 : frontier 4 1 f2436_state_r6_1_3_0 = [f2436_state_r6_1_3_0_0, f2436_state_r6_1_3_0_1, f2436_state_r6_1_3_0_2, f2436_state_r6_1_3_0_3, f2436_state_r6_1_3_0_4, f2436_state_r6_1_3_0_5] := by decide +kernel
theorem f2436_done_r6_1_3_0 : cutEval 4 f2436_state_r6_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_0]
  simp [f2436_done_r6_1_3_0_0, f2436_done_r6_1_3_0_1, f2436_done_r6_1_3_0_2, f2436_done_r6_1_3_0_3, f2436_done_r6_1_3_0_4, f2436_done_r6_1_3_0_5]
def f2436_state_r6_1_3_1 : CutState := ⟨15,[8706,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_1 : frontier 4 4 f2436_state_r6_1_3_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_1 : cutEval 4 f2436_state_r6_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_3_1]
  rfl
def f2436_state_r6_1_3_2_0_0 : CutState := ⟨13,[6145,9217,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_3_2_0_0 : frontier 4 5 f2436_state_r6_1_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_0_0 : cutEval 4 f2436_state_r6_1_3_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_3_2_0_0]
  rfl
def f2436_state_r6_1_3_2_0_1 : CutState := ⟨13,[6152,9217,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,273,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324]),(false,[208,336,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_3_2_0_1 : frontier 4 5 f2436_state_r6_1_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_0_1 : cutEval 4 f2436_state_r6_1_3_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_3_2_0_1]
  rfl
def f2436_state_r6_1_3_2_0_2 : CutState := ⟨13,[6176,9217,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,4113]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[324]),(false,[208,336,4176]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_3_2_0_2 : frontier 4 1 f2436_state_r6_1_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_0_2 : cutEval 4 f2436_state_r6_1_3_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_0_2]
  rfl
def f2436_state_r6_1_3_2_0_3 : CutState := ⟨13,[9217,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_3_2_0_3 : frontier 4 1 f2436_state_r6_1_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_0_3 : cutEval 4 f2436_state_r6_1_3_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_0_3]
  rfl
end ShanDenseSearch
