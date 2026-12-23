import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block14
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_2_3_0 : CutState := ⟨14,[4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r13_0_2_3_0 : frontier 4 1 f2436_state_r13_0_2_3_0 = [f2436_state_r13_0_2_3_0_0, f2436_state_r13_0_2_3_0_1, f2436_state_r13_0_2_3_0_2, f2436_state_r13_0_2_3_0_3, f2436_state_r13_0_2_3_0_4, f2436_state_r13_0_2_3_0_5] := by decide +kernel
theorem f2436_done_r13_0_2_3_0 : cutEval 4 f2436_state_r13_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_0]
  simp [f2436_done_r13_0_2_3_0_0, f2436_done_r13_0_2_3_0_1, f2436_done_r13_0_2_3_0_2, f2436_done_r13_0_2_3_0_3, f2436_done_r13_0_2_3_0_4, f2436_done_r13_0_2_3_0_5]
def f2436_state_r13_0_2_3_1_0 : CutState := ⟨13,[9217,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_1_0 : frontier 4 6 f2436_state_r13_0_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_1_0 : cutEval 4 f2436_state_r13_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_3_1_0]
  rfl
def f2436_state_r13_0_2_3_1_1 : CutState := ⟨13,[9218,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274]),(false,[2082]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[148,1044]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_1_1 : frontier 4 5 f2436_state_r13_0_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_1_1 : cutEval 4 f2436_state_r13_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_2_3_1_1]
  rfl
def f2436_state_r13_0_2_3_1_2 : CutState := ⟨13,[9232,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274]),(false,[]),(false,[194,322,2114,8258]),(false,[524,1036,2060,4108]),(false,[148,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r13_0_2_3_1_2 : frontier 4 1 f2436_state_r13_0_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_1_2 : cutEval 4 f2436_state_r13_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_1_2]
  rfl
def f2436_state_r13_0_2_3_1_3 : CutState := ⟨13,[9248,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[524,1036,2060,4108]),(false,[1044]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_1_3 : frontier 4 2 f2436_state_r13_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_1_3 : cutEval 4 f2436_state_r13_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_2_3_1_3]
  rfl
def f2436_state_r13_0_2_3_1_4 : CutState := ⟨13,[4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r13_0_2_3_1_4 : frontier 4 1 f2436_state_r13_0_2_3_1_4 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_1_4 : cutEval 4 f2436_state_r13_0_2_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_1_4]
  rfl
def f2436_state_r13_0_2_3_1 : CutState := ⟨14,[4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r13_0_2_3_1 : frontier 4 1 f2436_state_r13_0_2_3_1 = [f2436_state_r13_0_2_3_1_0, f2436_state_r13_0_2_3_1_1, f2436_state_r13_0_2_3_1_2, f2436_state_r13_0_2_3_1_3, f2436_state_r13_0_2_3_1_4] := by decide +kernel
theorem f2436_done_r13_0_2_3_1 : cutEval 4 f2436_state_r13_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_3_1]
  simp [f2436_done_r13_0_2_3_1_0, f2436_done_r13_0_2_3_1_1, f2436_done_r13_0_2_3_1_2, f2436_done_r13_0_2_3_1_3, f2436_done_r13_0_2_3_1_4]
def f2436_state_r13_0_2_3_2_0 : CutState := ⟨13,[9217,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,8260]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r13_0_2_3_2_0 : frontier 4 6 f2436_state_r13_0_2_3_2_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_3_2_0 : cutEval 4 f2436_state_r13_0_2_3_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_2_3_2_0]
  rfl
end ShanDenseSearch
