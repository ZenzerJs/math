import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_4_2_0_2_3 : CutState := ⟨12,[9224,8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_4_2_0_2_3 : frontier 4 4 f2436_state_r11_0_4_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2_3 : cutEval 4 f2436_state_r11_0_4_2_0_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_4_2_0_2_3]
  rfl
def f2436_state_r11_0_4_2_0_2_4 : CutState := ⟨12,[8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r11_0_4_2_0_2_4 : frontier 4 1 f2436_state_r11_0_4_2_0_2_4 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2_4 : cutEval 4 f2436_state_r11_0_4_2_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2_0_2_4]
  rfl
def f2436_state_r11_0_4_2_0_2 : CutState := ⟨13,[8720,4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r11_0_4_2_0_2 : frontier 4 1 f2436_state_r11_0_4_2_0_2 = [f2436_state_r11_0_4_2_0_2_0, f2436_state_r11_0_4_2_0_2_1, f2436_state_r11_0_4_2_0_2_2, f2436_state_r11_0_4_2_0_2_3, f2436_state_r11_0_4_2_0_2_4] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_2 : cutEval 4 f2436_state_r11_0_4_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2_0_2]
  simp [f2436_done_r11_0_4_2_0_2_0, f2436_done_r11_0_4_2_0_2_1, f2436_done_r11_0_4_2_0_2_2, f2436_done_r11_0_4_2_0_2_3, f2436_done_r11_0_4_2_0_2_4]
def f2436_state_r11_0_4_2_0_3 : CutState := ⟨13,[4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_0_4_2_0_3 : frontier 4 1 f2436_state_r11_0_4_2_0_3 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_0_3 : cutEval 4 f2436_state_r11_0_4_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2_0_3]
  rfl
def f2436_state_r11_0_4_2_0 : CutState := ⟨14,[4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_0_4_2_0 : frontier 4 1 f2436_state_r11_0_4_2_0 = [f2436_state_r11_0_4_2_0_0, f2436_state_r11_0_4_2_0_1, f2436_state_r11_0_4_2_0_2, f2436_state_r11_0_4_2_0_3] := by decide +kernel
theorem f2436_done_r11_0_4_2_0 : cutEval 4 f2436_state_r11_0_4_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2_0]
  simp [f2436_done_r11_0_4_2_0_0, f2436_done_r11_0_4_2_0_1, f2436_done_r11_0_4_2_0_2, f2436_done_r11_0_4_2_0_3]
def f2436_state_r11_0_4_2_1 : CutState := ⟨14,[4640,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[2144])],2,11⟩
theorem f2436_children_r11_0_4_2_1 : frontier 4 3 f2436_state_r11_0_4_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_1 : cutEval 4 f2436_state_r11_0_4_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_4_2_1]
  rfl
def f2436_state_r11_0_4_2_2 : CutState := ⟨14,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_0_4_2_2 : frontier 4 1 f2436_state_r11_0_4_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_4_2_2 : cutEval 4 f2436_state_r11_0_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2_2]
  rfl
def f2436_state_r11_0_4_2 : CutState := ⟨15,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r11_0_4_2 : frontier 4 1 f2436_state_r11_0_4_2 = [f2436_state_r11_0_4_2_0, f2436_state_r11_0_4_2_1, f2436_state_r11_0_4_2_2] := by decide +kernel
theorem f2436_done_r11_0_4_2 : cutEval 4 f2436_state_r11_0_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_4_2]
  simp [f2436_done_r11_0_4_2_0, f2436_done_r11_0_4_2_1, f2436_done_r11_0_4_2_2]
end ShanDenseSearch
