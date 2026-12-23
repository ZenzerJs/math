import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block46
import F2436Rep7Block47
import F2436Rep7Block48
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_2_3_3_1 : CutState := ⟨12,[6148,9224,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[274,2066]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[548,1060]),(false,[196,324,8260]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_2_3_3_1 : frontier 4 5 f2436_state_r7_0_4_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_3_1 : cutEval 4 f2436_state_r7_0_4_2_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_4_2_3_3_1]
  rfl
def f2436_state_r7_0_4_2_3_3_2 : CutState := ⟨12,[9224,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_2_3_3_2 : frontier 4 1 f2436_state_r7_0_4_2_3_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_3_2 : cutEval 4 f2436_state_r7_0_4_2_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_3_3_2]
  rfl
def f2436_state_r7_0_4_2_3_3 : CutState := ⟨13,[9224,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_2_3_3 : frontier 4 1 f2436_state_r7_0_4_2_3_3 = [f2436_state_r7_0_4_2_3_3_0, f2436_state_r7_0_4_2_3_3_1, f2436_state_r7_0_4_2_3_3_2] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_3 : cutEval 4 f2436_state_r7_0_4_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_3_3]
  simp [f2436_done_r7_0_4_2_3_3_0, f2436_done_r7_0_4_2_3_3_1, f2436_done_r7_0_4_2_3_3_2]
def f2436_state_r7_0_4_2_3_4 : CutState := ⟨13,[8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608])],2,11⟩
theorem f2436_children_r7_0_4_2_3_4 : frontier 4 1 f2436_state_r7_0_4_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_4 : cutEval 4 f2436_state_r7_0_4_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_3_4]
  rfl
def f2436_state_r7_0_4_2_3 : CutState := ⟨14,[8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608])],2,11⟩
theorem f2436_children_r7_0_4_2_3 : frontier 4 1 f2436_state_r7_0_4_2_3 = [f2436_state_r7_0_4_2_3_0, f2436_state_r7_0_4_2_3_1, f2436_state_r7_0_4_2_3_2, f2436_state_r7_0_4_2_3_3, f2436_state_r7_0_4_2_3_4] := by decide +kernel
theorem f2436_done_r7_0_4_2_3 : cutEval 4 f2436_state_r7_0_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_3]
  simp [f2436_done_r7_0_4_2_3_0, f2436_done_r7_0_4_2_3_1, f2436_done_r7_0_4_2_3_2, f2436_done_r7_0_4_2_3_3, f2436_done_r7_0_4_2_3_4]
def f2436_state_r7_0_4_2_4 : CutState := ⟨14,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r7_0_4_2_4 : frontier 4 1 f2436_state_r7_0_4_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_4 : cutEval 4 f2436_state_r7_0_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_4]
  rfl
def f2436_state_r7_0_4_2 : CutState := ⟨15,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r7_0_4_2 : frontier 4 1 f2436_state_r7_0_4_2 = [f2436_state_r7_0_4_2_0, f2436_state_r7_0_4_2_1, f2436_state_r7_0_4_2_2, f2436_state_r7_0_4_2_3, f2436_state_r7_0_4_2_4] := by decide +kernel
theorem f2436_done_r7_0_4_2 : cutEval 4 f2436_state_r7_0_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2]
  simp [f2436_done_r7_0_4_2_0, f2436_done_r7_0_4_2_1, f2436_done_r7_0_4_2_2, f2436_done_r7_0_4_2_3, f2436_done_r7_0_4_2_4]
def f2436_state_r7_0_4_3_0_0 : CutState := ⟨13,[9218,8705,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r7_0_4_3_0_0 : frontier 4 4 f2436_state_r7_0_4_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_0_0 : cutEval 4 f2436_state_r7_0_4_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_3_0_0]
  rfl
end ShanDenseSearch
