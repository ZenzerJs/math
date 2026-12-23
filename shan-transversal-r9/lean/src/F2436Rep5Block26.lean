import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block25
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_2_3_0_4 : CutState := ⟨13,[8705,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r5_0_2_3_0_4 : frontier 4 1 f2436_state_r5_0_2_3_0_4 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_0_4 : cutEval 4 f2436_state_r5_0_2_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_0_4]
  rfl
def f2436_state_r5_0_2_3_0 : CutState := ⟨14,[8705,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r5_0_2_3_0 : frontier 4 1 f2436_state_r5_0_2_3_0 = [f2436_state_r5_0_2_3_0_0, f2436_state_r5_0_2_3_0_1, f2436_state_r5_0_2_3_0_2, f2436_state_r5_0_2_3_0_3, f2436_state_r5_0_2_3_0_4] := by decide +kernel
theorem f2436_done_r5_0_2_3_0 : cutEval 4 f2436_state_r5_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_0]
  simp [f2436_done_r5_0_2_3_0_0, f2436_done_r5_0_2_3_0_1, f2436_done_r5_0_2_3_0_2, f2436_done_r5_0_2_3_0_3, f2436_done_r5_0_2_3_0_4]
def f2436_state_r5_0_2_3_1_0 : CutState := ⟨13,[9217,8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r5_0_2_3_1_0 : frontier 4 4 f2436_state_r5_0_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_1_0 : cutEval 4 f2436_state_r5_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_2_3_1_0]
  rfl
def f2436_state_r5_0_2_3_1_1 : CutState := ⟨13,[9220,8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[]),(false,[322]),(false,[140,524,2060,4108]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r5_0_2_3_1_1 : frontier 4 1 f2436_state_r5_0_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_1_1 : cutEval 4 f2436_state_r5_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_1_1]
  rfl
def f2436_state_r5_0_2_3_1_2 : CutState := ⟨13,[9232,8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,4114]),(false,[]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r5_0_2_3_1_2 : frontier 4 1 f2436_state_r5_0_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_1_2 : cutEval 4 f2436_state_r5_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_1_2]
  rfl
def f2436_state_r5_0_2_3_1_3 : CutState := ⟨13,[9248,8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r5_0_2_3_1_3 : frontier 4 5 f2436_state_r5_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_1_3 : cutEval 4 f2436_state_r5_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_2_3_1_3]
  rfl
def f2436_state_r5_0_2_3_1_4 : CutState := ⟨13,[8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r5_0_2_3_1_4 : frontier 4 1 f2436_state_r5_0_2_3_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_2_3_1_4 : cutEval 4 f2436_state_r5_0_2_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_1_4]
  rfl
def f2436_state_r5_0_2_3_1 : CutState := ⟨14,[8706,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r5_0_2_3_1 : frontier 4 1 f2436_state_r5_0_2_3_1 = [f2436_state_r5_0_2_3_1_0, f2436_state_r5_0_2_3_1_1, f2436_state_r5_0_2_3_1_2, f2436_state_r5_0_2_3_1_3, f2436_state_r5_0_2_3_1_4] := by decide +kernel
theorem f2436_done_r5_0_2_3_1 : cutEval 4 f2436_state_r5_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_3_1]
  simp [f2436_done_r5_0_2_3_1_0, f2436_done_r5_0_2_3_1_1, f2436_done_r5_0_2_3_1_2, f2436_done_r5_0_2_3_1_3, f2436_done_r5_0_2_3_1_4]
end ShanDenseSearch
