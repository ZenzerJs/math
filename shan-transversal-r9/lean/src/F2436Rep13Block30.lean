import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block29
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_4_2_0_5 : CutState := ⟨13,[4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_0_4_2_0_5 : frontier 4 1 f2436_state_r13_0_4_2_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_4_2_0_5 : cutEval 4 f2436_state_r13_0_4_2_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_2_0_5]
  rfl
def f2436_state_r13_0_4_2_0 : CutState := ⟨14,[4609,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_0_4_2_0 : frontier 4 1 f2436_state_r13_0_4_2_0 = [f2436_state_r13_0_4_2_0_0, f2436_state_r13_0_4_2_0_1, f2436_state_r13_0_4_2_0_2, f2436_state_r13_0_4_2_0_3, f2436_state_r13_0_4_2_0_4, f2436_state_r13_0_4_2_0_5] := by decide +kernel
theorem f2436_done_r13_0_4_2_0 : cutEval 4 f2436_state_r13_0_4_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_2_0]
  simp [f2436_done_r13_0_4_2_0_0, f2436_done_r13_0_4_2_0_1, f2436_done_r13_0_4_2_0_2, f2436_done_r13_0_4_2_0_3, f2436_done_r13_0_4_2_0_4, f2436_done_r13_0_4_2_0_5]
def f2436_state_r13_0_4_2_1 : CutState := ⟨14,[4640,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[2144])],2,11⟩
theorem f2436_children_r13_0_4_2_1 : frontier 4 6 f2436_state_r13_0_4_2_1 = [] := by decide +kernel
theorem f2436_done_r13_0_4_2_1 : cutEval 4 f2436_state_r13_0_4_2_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_4_2_1]
  rfl
def f2436_state_r13_0_4_2_2 : CutState := ⟨14,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r13_0_4_2_2 : frontier 4 1 f2436_state_r13_0_4_2_2 = [] := by decide +kernel
theorem f2436_done_r13_0_4_2_2 : cutEval 4 f2436_state_r13_0_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_2_2]
  rfl
def f2436_state_r13_0_4_2 : CutState := ⟨15,[2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r13_0_4_2 : frontier 4 1 f2436_state_r13_0_4_2 = [f2436_state_r13_0_4_2_0, f2436_state_r13_0_4_2_1, f2436_state_r13_0_4_2_2] := by decide +kernel
theorem f2436_done_r13_0_4_2 : cutEval 4 f2436_state_r13_0_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_2]
  simp [f2436_done_r13_0_4_2_0, f2436_done_r13_0_4_2_1, f2436_done_r13_0_4_2_2]
def f2436_state_r13_0_4_3_0_0_0 : CutState := ⟨12,[6152,9217,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194]),(false,[140,268,524,1036,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196]),(false,[336]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r13_0_4_3_0_0_0 : frontier 4 5 f2436_state_r13_0_4_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_4_3_0_0_0 : cutEval 4 f2436_state_r13_0_4_3_0_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_4_3_0_0_0]
  rfl
def f2436_state_r13_0_4_3_0_0_1 : CutState := ⟨12,[6176,9217,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274]),(false,[546]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276]),(false,[548]),(false,[196]),(false,[208,336]),(false,[608])],0,11⟩
theorem f2436_children_r13_0_4_3_0_0_1 : frontier 4 4 f2436_state_r13_0_4_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_4_3_0_0_1 : cutEval 4 f2436_state_r13_0_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_4_3_0_0_1]
  rfl
def f2436_state_r13_0_4_3_0_0_2 : CutState := ⟨12,[9217,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r13_0_4_3_0_0_2 : frontier 4 1 f2436_state_r13_0_4_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_4_3_0_0_2 : cutEval 4 f2436_state_r13_0_4_3_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_3_0_0_2]
  rfl
end ShanDenseSearch
