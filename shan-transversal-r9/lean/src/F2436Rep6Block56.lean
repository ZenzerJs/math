import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block52
import F2436Rep6Block53
import F2436Rep6Block54
import F2436Rep6Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_3_2_4_2 : CutState := ⟨13,[9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_3_2_4_2 : frontier 4 1 f2436_state_r6_1_3_2_4_2 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_2 : cutEval 4 f2436_state_r6_1_3_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_2]
  rfl
def f2436_state_r6_1_3_2_4 : CutState := ⟨14,[9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_3_2_4 : frontier 4 1 f2436_state_r6_1_3_2_4 = [f2436_state_r6_1_3_2_4_0, f2436_state_r6_1_3_2_4_1, f2436_state_r6_1_3_2_4_2] := by decide +kernel
theorem f2436_done_r6_1_3_2_4 : cutEval 4 f2436_state_r6_1_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4]
  simp [f2436_done_r6_1_3_2_4_0, f2436_done_r6_1_3_2_4_1, f2436_done_r6_1_3_2_4_2]
def f2436_state_r6_1_3_2_5 : CutState := ⟨14,[8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_2_5 : frontier 4 1 f2436_state_r6_1_3_2_5 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_5 : cutEval 4 f2436_state_r6_1_3_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_5]
  rfl
def f2436_state_r6_1_3_2 : CutState := ⟨15,[8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_2 : frontier 4 1 f2436_state_r6_1_3_2 = [f2436_state_r6_1_3_2_0, f2436_state_r6_1_3_2_1, f2436_state_r6_1_3_2_2, f2436_state_r6_1_3_2_3, f2436_state_r6_1_3_2_4, f2436_state_r6_1_3_2_5] := by decide +kernel
theorem f2436_done_r6_1_3_2 : cutEval 4 f2436_state_r6_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2]
  simp [f2436_done_r6_1_3_2_0, f2436_done_r6_1_3_2_1, f2436_done_r6_1_3_2_2, f2436_done_r6_1_3_2_3, f2436_done_r6_1_3_2_4, f2436_done_r6_1_3_2_5]
def f2436_state_r6_1_3_3 : CutState := ⟨15,[8712,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],3,11⟩
theorem f2436_children_r6_1_3_3 : frontier 4 5 f2436_state_r6_1_3_3 = [] := by decide +kernel
theorem f2436_done_r6_1_3_3 : cutEval 4 f2436_state_r6_1_3_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_3_3]
  rfl
def f2436_state_r6_1_3_4 : CutState := ⟨15,[8736,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[2144,4192])],3,11⟩
theorem f2436_children_r6_1_3_4 : frontier 4 4 f2436_state_r6_1_3_4 = [] := by decide +kernel
theorem f2436_done_r6_1_3_4 : cutEval 4 f2436_state_r6_1_3_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_3_4]
  rfl
def f2436_state_r6_1_3_5 : CutState := ⟨15,[2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],4,11⟩
theorem f2436_children_r6_1_3_5 : frontier 4 1 f2436_state_r6_1_3_5 = [] := by decide +kernel
theorem f2436_done_r6_1_3_5 : cutEval 4 f2436_state_r6_1_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_5]
  rfl
def f2436_state_r6_1_3 : CutState := ⟨16,[2576,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],4,11⟩
theorem f2436_children_r6_1_3 : frontier 4 1 f2436_state_r6_1_3 = [f2436_state_r6_1_3_0, f2436_state_r6_1_3_1, f2436_state_r6_1_3_2, f2436_state_r6_1_3_3, f2436_state_r6_1_3_4, f2436_state_r6_1_3_5] := by decide +kernel
theorem f2436_done_r6_1_3 : cutEval 4 f2436_state_r6_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3]
  simp [f2436_done_r6_1_3_0, f2436_done_r6_1_3_1, f2436_done_r6_1_3_2, f2436_done_r6_1_3_3, f2436_done_r6_1_3_4, f2436_done_r6_1_3_5]
end ShanDenseSearch
