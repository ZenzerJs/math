import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block64
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_0_1_5 : CutState := ⟨13,[8708,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_0_1_5 : frontier 4 1 f2436_state_r8_0_3_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_1_5 : cutEval 4 f2436_state_r8_0_3_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_1_5]
  rfl
def f2436_state_r8_0_3_0_1 : CutState := ⟨14,[8708,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_0_1 : frontier 4 1 f2436_state_r8_0_3_0_1 = [f2436_state_r8_0_3_0_1_0, f2436_state_r8_0_3_0_1_1, f2436_state_r8_0_3_0_1_2, f2436_state_r8_0_3_0_1_3, f2436_state_r8_0_3_0_1_4, f2436_state_r8_0_3_0_1_5] := by decide +kernel
theorem f2436_done_r8_0_3_0_1 : cutEval 4 f2436_state_r8_0_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_1]
  simp [f2436_done_r8_0_3_0_1_0, f2436_done_r8_0_3_0_1_1, f2436_done_r8_0_3_0_1_2, f2436_done_r8_0_3_0_1_3, f2436_done_r8_0_3_0_1_4, f2436_done_r8_0_3_0_1_5]
def f2436_state_r8_0_3_0_2_0 : CutState := ⟨13,[9217,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_0 : frontier 4 3 f2436_state_r8_0_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_0 : cutEval 4 f2436_state_r8_0_3_0_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_0_2_0]
  rfl
def f2436_state_r8_0_3_0_2_1 : CutState := ⟨13,[9218,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_1 : frontier 4 5 f2436_state_r8_0_3_0_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_1 : cutEval 4 f2436_state_r8_0_3_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_0_2_1]
  rfl
def f2436_state_r8_0_3_0_2_2 : CutState := ⟨13,[9220,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_2 : frontier 4 5 f2436_state_r8_0_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_2 : cutEval 4 f2436_state_r8_0_3_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_0_2_2]
  rfl
def f2436_state_r8_0_3_0_2_3 : CutState := ⟨13,[9232,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[548]),(false,[196,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_3 : frontier 4 2 f2436_state_r8_0_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_3 : cutEval 4 f2436_state_r8_0_3_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_3_0_2_3]
  rfl
def f2436_state_r8_0_3_0_2_4_0 : CutState := ⟨12,[10242,9248,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[546,4130]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_0_2_4_0 : frontier 4 5 f2436_state_r8_0_3_0_2_4_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_4_0 : cutEval 4 f2436_state_r8_0_3_0_2_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_0_2_4_0]
  rfl
def f2436_state_r8_0_3_0_2_4_1 : CutState := ⟨12,[10244,9248,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[274,8210]),(false,[2082]),(false,[2114]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[548,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_0_2_4_1 : frontier 4 4 f2436_state_r8_0_3_0_2_4_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_4_1 : cutEval 4 f2436_state_r8_0_3_0_2_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_0_2_4_1]
  rfl
end ShanDenseSearch
