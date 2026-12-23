import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block56
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_0_3_1_1_3 : CutState := ⟨12,[9248,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1041,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[1104]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r11_1_0_3_1_1_3 : frontier 4 4 f2436_state_r11_1_0_3_1_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1_3 : cutEval 4 f2436_state_r11_1_0_3_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_0_3_1_1_3]
  rfl
def f2436_state_r11_1_0_3_1_1_4 : CutState := ⟨12,[8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_3_1_1_4 : frontier 4 1 f2436_state_r11_1_0_3_1_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1_4 : cutEval 4 f2436_state_r11_1_0_3_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1_1_4]
  rfl
def f2436_state_r11_1_0_3_1_1 : CutState := ⟨13,[8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_3_1_1 : frontier 4 1 f2436_state_r11_1_0_3_1_1 = [f2436_state_r11_1_0_3_1_1_0, f2436_state_r11_1_0_3_1_1_1, f2436_state_r11_1_0_3_1_1_2, f2436_state_r11_1_0_3_1_1_3, f2436_state_r11_1_0_3_1_1_4] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1 : cutEval 4 f2436_state_r11_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1_1]
  simp [f2436_done_r11_1_0_3_1_1_0, f2436_done_r11_1_0_3_1_1_1, f2436_done_r11_1_0_3_1_1_2, f2436_done_r11_1_0_3_1_1_3, f2436_done_r11_1_0_3_1_1_4]
def f2436_state_r11_1_0_3_1_2 : CutState := ⟨13,[8736,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(false,[145,1041,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_3_1_2 : frontier 4 5 f2436_state_r11_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_2 : cutEval 4 f2436_state_r11_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_0_3_1_2]
  rfl
def f2436_state_r11_1_0_3_1_3 : CutState := ⟨13,[4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_3_1_3 : frontier 4 1 f2436_state_r11_1_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_3 : cutEval 4 f2436_state_r11_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1_3]
  rfl
def f2436_state_r11_1_0_3_1 : CutState := ⟨14,[4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_3_1 : frontier 4 1 f2436_state_r11_1_0_3_1 = [f2436_state_r11_1_0_3_1_0, f2436_state_r11_1_0_3_1_1, f2436_state_r11_1_0_3_1_2, f2436_state_r11_1_0_3_1_3] := by decide +kernel
theorem f2436_done_r11_1_0_3_1 : cutEval 4 f2436_state_r11_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1]
  simp [f2436_done_r11_1_0_3_1_0, f2436_done_r11_1_0_3_1_1, f2436_done_r11_1_0_3_1_2, f2436_done_r11_1_0_3_1_3]
def f2436_state_r11_1_0_3_2 : CutState := ⟨14,[4640,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9218,9224,9248]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r11_1_0_3_2 : frontier 4 3 f2436_state_r11_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_2 : cutEval 4 f2436_state_r11_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_0_3_2]
  rfl
def f2436_state_r11_1_0_3_3 : CutState := ⟨14,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_1_0_3_3 : frontier 4 1 f2436_state_r11_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_3 : cutEval 4 f2436_state_r11_1_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_3]
  rfl
end ShanDenseSearch
