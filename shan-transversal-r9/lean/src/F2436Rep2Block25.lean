import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block21
import F2436Rep2Block22
import F2436Rep2Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_4_0_5 : CutState := ⟨14,[4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_0_4_0_5 : frontier 4 1 f2436_state_r2_0_4_0_5 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_5 : cutEval 4 f2436_state_r2_0_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_5]
  rfl
def f2436_state_r2_0_4_0 : CutState := ⟨15,[4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_0_4_0 : frontier 4 1 f2436_state_r2_0_4_0 = [f2436_state_r2_0_4_0_0, f2436_state_r2_0_4_0_1, f2436_state_r2_0_4_0_2, f2436_state_r2_0_4_0_3, f2436_state_r2_0_4_0_4, f2436_state_r2_0_4_0_5] := by decide +kernel
theorem f2436_done_r2_0_4_0 : cutEval 4 f2436_state_r2_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0]
  simp [f2436_done_r2_0_4_0_0, f2436_done_r2_0_4_0_1, f2436_done_r2_0_4_0_2, f2436_done_r2_0_4_0_3, f2436_done_r2_0_4_0_4, f2436_done_r2_0_4_0_5]
def f2436_state_r2_0_4_1_0_0 : CutState := ⟨13,[6152,9217,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,522,1034,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,8260]),(false,[]),(false,[224,2144])],1,11⟩
theorem f2436_children_r2_0_4_1_0_0 : frontier 4 4 f2436_state_r2_0_4_1_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_1_0_0 : cutEval 4 f2436_state_r2_0_4_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_4_1_0_0]
  rfl
def f2436_state_r2_0_4_1_0_1 : CutState := ⟨13,[6160,9217,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,529]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,2084]),(false,[196,324,8260]),(false,[208,1104]),(false,[224,2144])],1,11⟩
theorem f2436_children_r2_0_4_1_0_1 : frontier 4 5 f2436_state_r2_0_4_1_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_1_0_1 : cutEval 4 f2436_state_r2_0_4_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_1_0_1]
  rfl
def f2436_state_r2_0_4_1_0_2 : CutState := ⟨13,[9217,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,8260]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r2_0_4_1_0_2 : frontier 4 1 f2436_state_r2_0_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_1_0_2 : cutEval 4 f2436_state_r2_0_4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_1_0_2]
  rfl
def f2436_state_r2_0_4_1_0 : CutState := ⟨14,[9217,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,324,8260]),(false,[208,1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r2_0_4_1_0 : frontier 4 1 f2436_state_r2_0_4_1_0 = [f2436_state_r2_0_4_1_0_0, f2436_state_r2_0_4_1_0_1, f2436_state_r2_0_4_1_0_2] := by decide +kernel
theorem f2436_done_r2_0_4_1_0 : cutEval 4 f2436_state_r2_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_1_0]
  simp [f2436_done_r2_0_4_1_0_0, f2436_done_r2_0_4_1_0_1, f2436_done_r2_0_4_1_0_2]
def f2436_state_r2_0_4_1_1 : CutState := ⟨14,[9218,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146]),(false,[162,2082]),(false,[194,322,2114,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[1044]),(false,[164,1060]),(false,[324,8260]),(false,[1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r2_0_4_1_1 : frontier 4 3 f2436_state_r2_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_1_1 : cutEval 4 f2436_state_r2_0_4_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_1_1]
  rfl
def f2436_state_r2_0_4_1_2 : CutState := ⟨14,[9220,4640,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[266,522,1034,2058,4106,8202]),(false,[1042]),(false,[162,1058]),(false,[322,8258]),(false,[140,268,524,2060,4108]),(false,[148]),(false,[164,2084]),(false,[196,324,2116,4164]),(false,[1104]),(false,[224,1120,2144])],2,11⟩
theorem f2436_children_r2_0_4_1_2 : frontier 4 3 f2436_state_r2_0_4_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_1_2 : cutEval 4 f2436_state_r2_0_4_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_1_2]
  rfl
end ShanDenseSearch
