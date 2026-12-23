import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_2_3_1_1 : CutState := ⟨13,[9220,8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[266,1034,4106]),(false,[146,274,1042]),(false,[1058]),(false,[322]),(false,[140,268,4108]),(false,[]),(false,[548]),(false,[]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_3_1_1 : frontier 4 1 f2436_state_r8_0_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_1_1 : cutEval 4 f2436_state_r8_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_1_1]
  rfl
def f2436_state_r8_0_2_3_1_2 : CutState := ⟨13,[9224,8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[1058,2082,4130]),(false,[322,2114,4162]),(false,[140,268,4108]),(false,[1044,8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_3_1_2 : frontier 4 4 f2436_state_r8_0_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_1_2 : cutEval 4 f2436_state_r8_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_3_1_2]
  rfl
def f2436_state_r8_0_2_3_1_3 : CutState := ⟨13,[9232,8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,2066]),(false,[162,1058]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[548,1060]),(false,[8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_3_1_3 : frontier 4 3 f2436_state_r8_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_1_3 : cutEval 4 f2436_state_r8_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_2_3_1_3]
  rfl
def f2436_state_r8_0_2_3_1_4 : CutState := ⟨13,[9248,8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,545,4129]),(false,[266,1034,4106]),(false,[146,274,1042]),(false,[162,2082,4130]),(false,[322,2114,4162]),(false,[268,1036,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_3_1_4 : frontier 4 2 f2436_state_r8_0_2_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_1_4 : cutEval 4 f2436_state_r8_0_2_3_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_2_3_1_4]
  rfl
def f2436_state_r8_0_2_3_1_5 : CutState := ⟨13,[8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[548,1060]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_3_1_5 : frontier 4 1 f2436_state_r8_0_2_3_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_1_5 : cutEval 4 f2436_state_r8_0_2_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_1_5]
  rfl
def f2436_state_r8_0_2_3_1 : CutState := ⟨14,[8706,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[548,1060]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_3_1 : frontier 4 1 f2436_state_r8_0_2_3_1 = [f2436_state_r8_0_2_3_1_0, f2436_state_r8_0_2_3_1_1, f2436_state_r8_0_2_3_1_2, f2436_state_r8_0_2_3_1_3, f2436_state_r8_0_2_3_1_4, f2436_state_r8_0_2_3_1_5] := by decide +kernel
theorem f2436_done_r8_0_2_3_1 : cutEval 4 f2436_state_r8_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_1]
  simp [f2436_done_r8_0_2_3_1_0, f2436_done_r8_0_2_3_1_1, f2436_done_r8_0_2_3_1_2, f2436_done_r8_0_2_3_1_3, f2436_done_r8_0_2_3_1_4, f2436_done_r8_0_2_3_1_5]
def f2436_state_r8_0_2_3_2_0_0 : CutState := ⟨12,[10242,9217,8708,4624,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[1042]),(false,[546,1058]),(false,[]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[2084]),(false,[324]),(false,[2128]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r8_0_2_3_2_0_0 : frontier 4 4 f2436_state_r8_0_2_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_2_0_0 : cutEval 4 f2436_state_r8_0_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_3_2_0_0]
  rfl
def f2436_state_r8_0_2_3_2_0_1 : CutState := ⟨12,[10256,9217,8708,4624,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[2084]),(false,[196,324]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_2_3_2_0_1 : frontier 4 1 f2436_state_r8_0_2_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_2_0_1 : cutEval 4 f2436_state_r8_0_2_3_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_2_0_1]
  rfl
end ShanDenseSearch
