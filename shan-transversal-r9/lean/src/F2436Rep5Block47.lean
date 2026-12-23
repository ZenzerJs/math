import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_4_3_0 : CutState := ⟨14,[8705,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_0_4_3_0 : frontier 4 1 f2436_state_r5_0_4_3_0 = [f2436_state_r5_0_4_3_0_0, f2436_state_r5_0_4_3_0_1, f2436_state_r5_0_4_3_0_2, f2436_state_r5_0_4_3_0_3, f2436_state_r5_0_4_3_0_4] := by decide +kernel
theorem f2436_done_r5_0_4_3_0 : cutEval 4 f2436_state_r5_0_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_3_0]
  simp [f2436_done_r5_0_4_3_0_0, f2436_done_r5_0_4_3_0_1, f2436_done_r5_0_4_3_0_2, f2436_done_r5_0_4_3_0_3, f2436_done_r5_0_4_3_0_4]
def f2436_state_r5_0_4_3_1_0_0 : CutState := ⟨12,[10244,9217,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[274]),(false,[2082]),(false,[322]),(false,[140,268,524,1036,4108]),(false,[1044]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r5_0_4_3_1_0_0 : frontier 4 5 f2436_state_r5_0_4_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_0_0 : cutEval 4 f2436_state_r5_0_4_3_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_4_3_1_0_0]
  rfl
def f2436_state_r5_0_4_3_1_0_1 : CutState := ⟨12,[10248,9217,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322]),(false,[140,268,524,1036,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r5_0_4_3_1_0_1 : frontier 4 5 f2436_state_r5_0_4_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_0_1 : cutEval 4 f2436_state_r5_0_4_3_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_4_3_1_0_1]
  rfl
def f2436_state_r5_0_4_3_1_0_2 : CutState := ⟨12,[9217,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_4_3_1_0_2 : frontier 4 1 f2436_state_r5_0_4_3_1_0_2 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_0_2 : cutEval 4 f2436_state_r5_0_4_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_3_1_0_2]
  rfl
def f2436_state_r5_0_4_3_1_0 : CutState := ⟨13,[9217,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_4_3_1_0 : frontier 4 1 f2436_state_r5_0_4_3_1_0 = [f2436_state_r5_0_4_3_1_0_0, f2436_state_r5_0_4_3_1_0_1, f2436_state_r5_0_4_3_1_0_2] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_0 : cutEval 4 f2436_state_r5_0_4_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_3_1_0]
  simp [f2436_done_r5_0_4_3_1_0_0, f2436_done_r5_0_4_3_1_0_1, f2436_done_r5_0_4_3_1_0_2]
def f2436_state_r5_0_4_3_1_1 : CutState := ⟨13,[9220,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[]),(false,[322]),(false,[140,268,524,2060,4108]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_4_3_1_1 : frontier 4 1 f2436_state_r5_0_4_3_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_1 : cutEval 4 f2436_state_r5_0_4_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_3_1_1]
  rfl
def f2436_state_r5_0_4_3_1_2 : CutState := ⟨13,[9224,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_3_1_2 : frontier 4 5 f2436_state_r5_0_4_3_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_2 : cutEval 4 f2436_state_r5_0_4_3_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_4_3_1_2]
  rfl
def f2436_state_r5_0_4_3_1_3 : CutState := ⟨13,[9232,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274]),(false,[]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_4_3_1_3 : frontier 4 1 f2436_state_r5_0_4_3_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_4_3_1_3 : cutEval 4 f2436_state_r5_0_4_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_4_3_1_3]
  rfl
end ShanDenseSearch
