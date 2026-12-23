import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_2_2_3 : CutState := ⟨14,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],3,11⟩
theorem f2436_children_r13_0_2_2_3 : frontier 4 1 f2436_state_r13_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_2_3 : cutEval 4 f2436_state_r13_0_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_2_3]
  rfl
def f2436_state_r13_0_2_2 : CutState := ⟨15,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],3,11⟩
theorem f2436_children_r13_0_2_2 : frontier 4 1 f2436_state_r13_0_2_2 = [f2436_state_r13_0_2_2_0, f2436_state_r13_0_2_2_1, f2436_state_r13_0_2_2_2, f2436_state_r13_0_2_2_3] := by decide +kernel
theorem f2436_done_r13_0_2_2 : cutEval 4 f2436_state_r13_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_2]
  simp [f2436_done_r13_0_2_2_0, f2436_done_r13_0_2_2_1, f2436_done_r13_0_2_2_2, f2436_done_r13_0_2_2_3]
def f2436_state_r13_0_2_3_0_0 : CutState := ⟨13,[9217,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_0_0 : frontier 4 6 f2436_state_r13_0_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_0 : cutEval 4 f2436_state_r13_0_2_3_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_3_0_0]
  rfl
def f2436_state_r13_0_2_3_0_1 : CutState := ⟨13,[9218,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_0_1 : frontier 4 6 f2436_state_r13_0_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_1 : cutEval 4 f2436_state_r13_0_2_3_0_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_3_0_1]
  rfl
def f2436_state_r13_0_2_3_0_2 : CutState := ⟨13,[9220,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,524,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_0_2 : frontier 4 6 f2436_state_r13_0_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_2 : cutEval 4 f2436_state_r13_0_2_3_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_3_0_2]
  rfl
def f2436_state_r13_0_2_3_0_3 : CutState := ⟨13,[9232,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r13_0_2_3_0_3 : frontier 4 1 f2436_state_r13_0_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_3 : cutEval 4 f2436_state_r13_0_2_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_0_3]
  rfl
def f2436_state_r13_0_2_3_0_4 : CutState := ⟨13,[9248,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_0_4 : frontier 4 3 f2436_state_r13_0_2_3_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_4 : cutEval 4 f2436_state_r13_0_2_3_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_2_3_0_4]
  rfl
def f2436_state_r13_0_2_3_0_5 : CutState := ⟨13,[4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r13_0_2_3_0_5 : frontier 4 1 f2436_state_r13_0_2_3_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_0_5 : cutEval 4 f2436_state_r13_0_2_3_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_0_5]
  rfl
end ShanDenseSearch
