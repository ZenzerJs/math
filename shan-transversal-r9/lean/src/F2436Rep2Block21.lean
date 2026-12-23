import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block19
import F2436Rep2Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_3 : CutState := ⟨16,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r2_0_3 : frontier 4 1 f2436_state_r2_0_3 = [f2436_state_r2_0_3_0, f2436_state_r2_0_3_1, f2436_state_r2_0_3_2] := by decide +kernel
theorem f2436_done_r2_0_3 : cutEval 4 f2436_state_r2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_3]
  simp [f2436_done_r2_0_3_0, f2436_done_r2_0_3_1, f2436_done_r2_0_3_2]
def f2436_state_r2_0_4_0_0_0 : CutState := ⟨13,[6152,9217,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194]),(false,[140,268,524,1036,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196]),(false,[336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_0_0 : frontier 4 5 f2436_state_r2_0_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_0_0 : cutEval 4 f2436_state_r2_0_4_0_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_0_0_0]
  rfl
def f2436_state_r2_0_4_0_0_1 : CutState := ⟨13,[6160,9217,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[162,546,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[164,548,2084,4132]),(false,[196]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_0_1 : frontier 4 5 f2436_state_r2_0_4_0_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_0_1 : cutEval 4 f2436_state_r2_0_4_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_0_0_1]
  rfl
def f2436_state_r2_0_4_0_0_2 : CutState := ⟨13,[6176,9217,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066]),(false,[162,546,1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[164,548,1060]),(false,[196]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r2_0_4_0_0_2 : frontier 4 3 f2436_state_r2_0_4_0_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_0_2 : cutEval 4 f2436_state_r2_0_4_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_0_2]
  rfl
def f2436_state_r2_0_4_0_0_3 : CutState := ⟨13,[9217,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_0_3 : frontier 4 1 f2436_state_r2_0_4_0_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_0_3 : cutEval 4 f2436_state_r2_0_4_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_0_3]
  rfl
def f2436_state_r2_0_4_0_0 : CutState := ⟨14,[9217,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_0 : frontier 4 1 f2436_state_r2_0_4_0_0 = [f2436_state_r2_0_4_0_0_0, f2436_state_r2_0_4_0_0_1, f2436_state_r2_0_4_0_0_2, f2436_state_r2_0_4_0_0_3] := by decide +kernel
theorem f2436_done_r2_0_4_0_0 : cutEval 4 f2436_state_r2_0_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_0]
  simp [f2436_done_r2_0_4_0_0_0, f2436_done_r2_0_4_0_0_1, f2436_done_r2_0_4_0_0_2, f2436_done_r2_0_4_0_0_3]
def f2436_state_r2_0_4_0_1_0 : CutState := ⟨13,[6146,9218,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274]),(false,[162,546]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[276]),(false,[164]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_1_0 : frontier 4 6 f2436_state_r2_0_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_1_0 : cutEval 4 f2436_state_r2_0_4_0_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_0_4_0_1_0]
  rfl
def f2436_state_r2_0_4_0_1_1 : CutState := ⟨13,[6152,9218,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,8204]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[]),(false,[336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_1_1 : frontier 4 5 f2436_state_r2_0_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_1_1 : cutEval 4 f2436_state_r2_0_4_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_0_1_1]
  rfl
end ShanDenseSearch
