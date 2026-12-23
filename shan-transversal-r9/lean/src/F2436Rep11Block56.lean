import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_0_2_2 : CutState := ⟨14,[4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9218,9224,9248]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r11_1_0_2_2 : frontier 4 6 f2436_state_r11_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_2_2 : cutEval 4 f2436_state_r11_1_0_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r11_1_0_2_2]
  rfl
def f2436_state_r11_1_0_2_3 : CutState := ⟨14,[2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_1_0_2_3 : frontier 4 1 f2436_state_r11_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_2_3 : cutEval 4 f2436_state_r11_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_2_3]
  rfl
def f2436_state_r11_1_0_2 : CutState := ⟨15,[2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624,4640]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9224,9232,9248]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_1_0_2 : frontier 4 1 f2436_state_r11_1_0_2 = [f2436_state_r11_1_0_2_0, f2436_state_r11_1_0_2_1, f2436_state_r11_1_0_2_2, f2436_state_r11_1_0_2_3] := by decide +kernel
theorem f2436_done_r11_1_0_2 : cutEval 4 f2436_state_r11_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_2]
  simp [f2436_done_r11_1_0_2_0, f2436_done_r11_1_0_2_1, f2436_done_r11_1_0_2_2, f2436_done_r11_1_0_2_3]
def f2436_state_r11_1_0_3_0 : CutState := ⟨14,[4609,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9224,9232,9248]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_1_0_3_0 : frontier 4 4 f2436_state_r11_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_0 : cutEval 4 f2436_state_r11_1_0_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_0_3_0]
  rfl
def f2436_state_r11_1_0_3_1_0 : CutState := ⟨13,[8706,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_3_1_0 : frontier 4 5 f2436_state_r11_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_0 : cutEval 4 f2436_state_r11_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_0_3_1_0]
  rfl
def f2436_state_r11_1_0_3_1_1_0 : CutState := ⟨12,[9218,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,1104,4176]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r11_1_0_3_1_1_0 : frontier 4 1 f2436_state_r11_1_0_3_1_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1_0 : cutEval 4 f2436_state_r11_1_0_3_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1_1_0]
  rfl
def f2436_state_r11_1_0_3_1_1_1 : CutState := ⟨12,[9224,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r11_1_0_3_1_1_1 : frontier 4 5 f2436_state_r11_1_0_3_1_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1_1 : cutEval 4 f2436_state_r11_1_0_3_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_0_3_1_1_1]
  rfl
def f2436_state_r11_1_0_3_1_1_2 : CutState := ⟨12,[9232,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[545,1057,2081,4129]),(false,[138,1034,8202]),(false,[]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[]),(false,[324,2116]),(false,[208,4176]),(false,[608])],0,11⟩
theorem f2436_children_r11_1_0_3_1_1_2 : frontier 4 1 f2436_state_r11_1_0_3_1_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_3_1_1_2 : cutEval 4 f2436_state_r11_1_0_3_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_3_1_1_2]
  rfl
end ShanDenseSearch
