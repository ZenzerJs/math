import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block73
import F2436Rep8Block74
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_3_0 : CutState := ⟨14,[8705,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_3_0 : frontier 4 1 f2436_state_r8_0_3_3_0 = [f2436_state_r8_0_3_3_0_0, f2436_state_r8_0_3_3_0_1, f2436_state_r8_0_3_3_0_2, f2436_state_r8_0_3_3_0_3, f2436_state_r8_0_3_3_0_4, f2436_state_r8_0_3_3_0_5] := by decide +kernel
theorem f2436_done_r8_0_3_3_0 : cutEval 4 f2436_state_r8_0_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_0]
  simp [f2436_done_r8_0_3_3_0_0, f2436_done_r8_0_3_3_0_1, f2436_done_r8_0_3_3_0_2, f2436_done_r8_0_3_3_0_3, f2436_done_r8_0_3_3_0_4, f2436_done_r8_0_3_3_0_5]
def f2436_state_r8_0_3_3_1_0 : CutState := ⟨13,[9217,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_3_1_0 : frontier 4 4 f2436_state_r8_0_3_3_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_0 : cutEval 4 f2436_state_r8_0_3_3_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_3_1_0]
  rfl
def f2436_state_r8_0_3_3_1_1 : CutState := ⟨13,[9220,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[274,1042]),(false,[]),(false,[322]),(false,[140,268,2060]),(false,[]),(false,[548]),(false,[]),(false,[1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_3_1_1 : frontier 4 1 f2436_state_r8_0_3_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_1 : cutEval 4 f2436_state_r8_0_3_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1_1]
  rfl
def f2436_state_r8_0_3_3_1_2_0 : CutState := ⟨12,[10244,9224,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[274]),(false,[2082]),(false,[322,2114]),(false,[140,268]),(false,[1044]),(false,[548]),(false,[]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_3_1_2_0 : frontier 4 3 f2436_state_r8_0_3_3_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_2_0 : cutEval 4 f2436_state_r8_0_3_3_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_3_1_2_0]
  rfl
def f2436_state_r8_0_3_3_1_2_1 : CutState := ⟨12,[10272,9224,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058]),(false,[274]),(false,[4130]),(false,[194,322,2114,4162]),(false,[140,268,2060]),(false,[8212]),(false,[548]),(false,[8260]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_3_1_2_1 : frontier 4 4 f2436_state_r8_0_3_3_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_2_1 : cutEval 4 f2436_state_r8_0_3_3_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_3_1_2_1]
  rfl
def f2436_state_r8_0_3_3_1_2_2 : CutState := ⟨12,[9224,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,2060]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_3_1_2_2 : frontier 4 1 f2436_state_r8_0_3_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_2_2 : cutEval 4 f2436_state_r8_0_3_3_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1_2_2]
  rfl
def f2436_state_r8_0_3_3_1_2 : CutState := ⟨13,[9224,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,2060]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_3_1_2 : frontier 4 1 f2436_state_r8_0_3_3_1_2 = [f2436_state_r8_0_3_3_1_2_0, f2436_state_r8_0_3_3_1_2_1, f2436_state_r8_0_3_3_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_2 : cutEval 4 f2436_state_r8_0_3_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1_2]
  simp [f2436_done_r8_0_3_3_1_2_0, f2436_done_r8_0_3_3_1_2_1, f2436_done_r8_0_3_3_1_2_2]
def f2436_state_r8_0_3_3_1_3 : CutState := ⟨13,[9232,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,4114]),(false,[]),(false,[322,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[548]),(false,[8260]),(false,[208,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_3_1_3 : frontier 4 1 f2436_state_r8_0_3_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_3 : cutEval 4 f2436_state_r8_0_3_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1_3]
  rfl
end ShanDenseSearch
