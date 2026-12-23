import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block75
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_3_1_4 : CutState := ⟨13,[9248,8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,1042]),(false,[2082,4130]),(false,[322,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[1104]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_3_1_4 : frontier 4 5 f2436_state_r8_0_3_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_4 : cutEval 4 f2436_state_r8_0_3_3_1_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_3_1_4]
  rfl
def f2436_state_r8_0_3_3_1_5 : CutState := ⟨13,[8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_3_1_5 : frontier 4 1 f2436_state_r8_0_3_3_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_1_5 : cutEval 4 f2436_state_r8_0_3_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1_5]
  rfl
def f2436_state_r8_0_3_3_1 : CutState := ⟨14,[8706,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,4114]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_3_1 : frontier 4 1 f2436_state_r8_0_3_3_1 = [f2436_state_r8_0_3_3_1_0, f2436_state_r8_0_3_3_1_1, f2436_state_r8_0_3_3_1_2, f2436_state_r8_0_3_3_1_3, f2436_state_r8_0_3_3_1_4, f2436_state_r8_0_3_3_1_5] := by decide +kernel
theorem f2436_done_r8_0_3_3_1 : cutEval 4 f2436_state_r8_0_3_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_1]
  simp [f2436_done_r8_0_3_3_1_0, f2436_done_r8_0_3_3_1_1, f2436_done_r8_0_3_3_1_2, f2436_done_r8_0_3_3_1_3, f2436_done_r8_0_3_3_1_4, f2436_done_r8_0_3_3_1_5]
def f2436_state_r8_0_3_3_2_0 : CutState := ⟨13,[9217,8708,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036,2060]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,324]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_3_2_0 : frontier 4 4 f2436_state_r8_0_3_3_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_2_0 : cutEval 4 f2436_state_r8_0_3_3_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_3_2_0]
  rfl
def f2436_state_r8_0_3_3_2_1 : CutState := ⟨13,[9218,8708,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[276,1044]),(false,[]),(false,[324]),(false,[1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_3_2_1 : frontier 4 1 f2436_state_r8_0_3_3_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_2_1 : cutEval 4 f2436_state_r8_0_3_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_2_1]
  rfl
def f2436_state_r8_0_3_3_2_2_0 : CutState := ⟨12,[10242,9224,8708,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,2060]),(false,[276]),(false,[2084]),(false,[324,2116]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_3_2_2_0 : frontier 4 3 f2436_state_r8_0_3_3_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_2_2_0 : cutEval 4 f2436_state_r8_0_3_3_2_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_3_2_2_0]
  rfl
def f2436_state_r8_0_3_3_2_2_1 : CutState := ⟨12,[10272,9224,8708,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[276]),(false,[4132]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_3_2_2_1 : frontier 4 5 f2436_state_r8_0_3_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_2_2_1 : cutEval 4 f2436_state_r8_0_3_3_2_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_3_2_2_1]
  rfl
def f2436_state_r8_0_3_3_2_2_2 : CutState := ⟨12,[9224,8708,4616,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_3_2_2_2 : frontier 4 1 f2436_state_r8_0_3_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_2_2_2 : cutEval 4 f2436_state_r8_0_3_3_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_2_2_2]
  rfl
end ShanDenseSearch
