import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block09
import F2436Rep11Block19
import F2436Rep11Block31
import F2436Rep11Block41
import F2436Rep11Block42
import F2436Rep11Block44
import F2436Rep11Block45
import F2436Rep11Block49
import F2436Rep11Block50
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4 : CutState := ⟨16,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem f2436_children_r11_0_4 : frontier 4 1 f2436_state_r11_0_4 = [f2436_state_r11_0_4_0, f2436_state_r11_0_4_1, f2436_state_r11_0_4_2, f2436_state_r11_0_4_3, f2436_state_r11_0_4_4, f2436_state_r11_0_4_5] := by decide +kernel
theorem f2436_done_r11_0_4 : cutEval 4 f2436_state_r11_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4]
  simp [f2436_done_r11_0_4_0, f2436_done_r11_0_4_1, f2436_done_r11_0_4_2, f2436_done_r11_0_4_3, f2436_done_r11_0_4_4, f2436_done_r11_0_4_5]
def f2436_state_r11_0_5 : CutState := ⟨16,[2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r11_0_5 : frontier 4 1 f2436_state_r11_0_5 = [] := by decide +kernel
theorem f2436_done_r11_0_5 : cutEval 4 f2436_state_r11_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_5]
  rfl
def f2436_state_r11_0 : CutState := ⟨17,[2305,7,56,73,896,3200,12416,5376],[(true,[8450,8452,8456,8464,8480]),(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r11_0 : frontier 4 1 f2436_state_r11_0 = [f2436_state_r11_0_0, f2436_state_r11_0_1, f2436_state_r11_0_2, f2436_state_r11_0_3, f2436_state_r11_0_4, f2436_state_r11_0_5] := by decide +kernel
theorem f2436_done_r11_0 : cutEval 4 f2436_state_r11_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0]
  simp [f2436_done_r11_0_0, f2436_done_r11_0_1, f2436_done_r11_0_2, f2436_done_r11_0_3, f2436_done_r11_0_4, f2436_done_r11_0_5]
def f2436_state_r11_1_0_0_0_0 : CutState := ⟨13,[8706,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r11_1_0_0_0_0 : frontier 4 1 f2436_state_r11_1_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_0_0_0_0 : cutEval 4 f2436_state_r11_1_0_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_0_0_0]
  rfl
def f2436_state_r11_1_0_0_0_1_0 : CutState := ⟨12,[9218,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],0,11⟩
theorem f2436_children_r11_1_0_0_0_1_0 : frontier 4 1 f2436_state_r11_1_0_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_0_0_0_1_0 : cutEval 4 f2436_state_r11_1_0_0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_0_0_0_1_0]
  rfl
def f2436_state_r11_1_0_0_0_1_1 : CutState := ⟨12,[9224,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[208,592,1104]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r11_1_0_0_0_1_1 : frontier 4 3 f2436_state_r11_1_0_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_0_0_0_1_1 : cutEval 4 f2436_state_r11_1_0_0_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_0_0_0_1_1]
  rfl
def f2436_state_r11_1_0_0_0_1_2 : CutState := ⟨12,[9232,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[1057,4129]),(false,[138,1034,8202]),(false,[530]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116]),(false,[208,592,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_1_0_0_0_1_2 : frontier 4 4 f2436_state_r11_1_0_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_0_0_0_1_2 : cutEval 4 f2436_state_r11_1_0_0_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_0_0_0_1_2]
  rfl
def f2436_state_r11_1_0_0_0_1_3 : CutState := ⟨12,[9248,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1041,4113]),(false,[161,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116]),(false,[592,1104]),(false,[224,608,2144,4192])],0,11⟩
theorem f2436_children_r11_1_0_0_0_1_3 : frontier 4 4 f2436_state_r11_1_0_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_0_0_0_1_3 : cutEval 4 f2436_state_r11_1_0_0_0_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_0_0_0_1_3]
  rfl
end ShanDenseSearch
