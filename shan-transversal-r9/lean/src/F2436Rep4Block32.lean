import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block28
import F2436Rep4Block29
import F2436Rep4Block30
import F2436Rep4Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_4_0_3 : CutState := ⟨14,[8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_0_4_0_3 : frontier 4 1 f2436_state_r4_0_4_0_3 = [f2436_state_r4_0_4_0_3_0, f2436_state_r4_0_4_0_3_1, f2436_state_r4_0_4_0_3_2, f2436_state_r4_0_4_0_3_3, f2436_state_r4_0_4_0_3_4] := by decide +kernel
theorem f2436_done_r4_0_4_0_3 : cutEval 4 f2436_state_r4_0_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0_3]
  simp [f2436_done_r4_0_4_0_3_0, f2436_done_r4_0_4_0_3_1, f2436_done_r4_0_4_0_3_2, f2436_done_r4_0_4_0_3_3, f2436_done_r4_0_4_0_3_4]
def f2436_state_r4_0_4_0_4 : CutState := ⟨14,[4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r4_0_4_0_4 : frontier 4 1 f2436_state_r4_0_4_0_4 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_4 : cutEval 4 f2436_state_r4_0_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0_4]
  rfl
def f2436_state_r4_0_4_0 : CutState := ⟨15,[4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r4_0_4_0 : frontier 4 1 f2436_state_r4_0_4_0 = [f2436_state_r4_0_4_0_0, f2436_state_r4_0_4_0_1, f2436_state_r4_0_4_0_2, f2436_state_r4_0_4_0_3, f2436_state_r4_0_4_0_4] := by decide +kernel
theorem f2436_done_r4_0_4_0 : cutEval 4 f2436_state_r4_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0]
  simp [f2436_done_r4_0_4_0_0, f2436_done_r4_0_4_0_1, f2436_done_r4_0_4_0_2, f2436_done_r4_0_4_0_3, f2436_done_r4_0_4_0_4]
def f2436_state_r4_0_4_1_0 : CutState := ⟨14,[8705,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6146,6148,6152,6160]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[8260]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r4_0_4_1_0 : frontier 4 5 f2436_state_r4_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_4_1_0 : cutEval 4 f2436_state_r4_0_4_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_4_1_0]
  rfl
def f2436_state_r4_0_4_1_1 : CutState := ⟨14,[8706,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[1060]),(false,[8260]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r4_0_4_1_1 : frontier 4 3 f2436_state_r4_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_4_1_1 : cutEval 4 f2436_state_r4_0_4_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_4_1_1]
  rfl
def f2436_state_r4_0_4_1_2 : CutState := ⟨14,[8708,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6148,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r4_0_4_1_2 : frontier 4 3 f2436_state_r4_0_4_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_4_1_2 : cutEval 4 f2436_state_r4_0_4_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_4_1_2]
  rfl
def f2436_state_r4_0_4_1_3 : CutState := ⟨14,[8712,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[1120])],2,11⟩
theorem f2436_children_r4_0_4_1_3 : frontier 4 3 f2436_state_r4_0_4_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_4_1_3 : cutEval 4 f2436_state_r4_0_4_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_4_1_3]
  rfl
def f2436_state_r4_0_4_1_4 : CutState := ⟨14,[8720,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6152,6160]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[1060]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[1120])],2,11⟩
theorem f2436_children_r4_0_4_1_4 : frontier 4 3 f2436_state_r4_0_4_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_4_1_4 : cutEval 4 f2436_state_r4_0_4_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_4_1_4]
  rfl
end ShanDenseSearch
