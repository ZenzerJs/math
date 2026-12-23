import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block63
import F2436Rep8Block65
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_0_2_4_2 : CutState := ⟨12,[9248,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_4_2 : frontier 4 1 f2436_state_r8_0_3_0_2_4_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_4_2 : cutEval 4 f2436_state_r8_0_3_0_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_2_4_2]
  rfl
def f2436_state_r8_0_3_0_2_4 : CutState := ⟨13,[9248,8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_0_2_4 : frontier 4 1 f2436_state_r8_0_3_0_2_4 = [f2436_state_r8_0_3_0_2_4_0, f2436_state_r8_0_3_0_2_4_1, f2436_state_r8_0_3_0_2_4_2] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_4 : cutEval 4 f2436_state_r8_0_3_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_2_4]
  simp [f2436_done_r8_0_3_0_2_4_0, f2436_done_r8_0_3_0_2_4_1, f2436_done_r8_0_3_0_2_4_2]
def f2436_state_r8_0_3_0_2_5 : CutState := ⟨13,[8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r8_0_3_0_2_5 : frontier 4 1 f2436_state_r8_0_3_0_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_2_5 : cutEval 4 f2436_state_r8_0_3_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_2_5]
  rfl
def f2436_state_r8_0_3_0_2 : CutState := ⟨14,[8712,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r8_0_3_0_2 : frontier 4 1 f2436_state_r8_0_3_0_2 = [f2436_state_r8_0_3_0_2_0, f2436_state_r8_0_3_0_2_1, f2436_state_r8_0_3_0_2_2, f2436_state_r8_0_3_0_2_3, f2436_state_r8_0_3_0_2_4, f2436_state_r8_0_3_0_2_5] := by decide +kernel
theorem f2436_done_r8_0_3_0_2 : cutEval 4 f2436_state_r8_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_2]
  simp [f2436_done_r8_0_3_0_2_0, f2436_done_r8_0_3_0_2_1, f2436_done_r8_0_3_0_2_2, f2436_done_r8_0_3_0_2_3, f2436_done_r8_0_3_0_2_4, f2436_done_r8_0_3_0_2_5]
def f2436_state_r8_0_3_0_3 : CutState := ⟨14,[8736,4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10242,10244,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_0_3 : frontier 4 4 f2436_state_r8_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_3 : cutEval 4 f2436_state_r8_0_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_0_3]
  rfl
def f2436_state_r8_0_3_0_4 : CutState := ⟨14,[4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_3_0_4 : frontier 4 1 f2436_state_r8_0_3_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_3_0_4 : cutEval 4 f2436_state_r8_0_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0_4]
  rfl
def f2436_state_r8_0_3_0 : CutState := ⟨15,[4609,2576,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_3_0 : frontier 4 1 f2436_state_r8_0_3_0 = [f2436_state_r8_0_3_0_0, f2436_state_r8_0_3_0_1, f2436_state_r8_0_3_0_2, f2436_state_r8_0_3_0_3, f2436_state_r8_0_3_0_4] := by decide +kernel
theorem f2436_done_r8_0_3_0 : cutEval 4 f2436_state_r8_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_0]
  simp [f2436_done_r8_0_3_0_0, f2436_done_r8_0_3_0_1, f2436_done_r8_0_3_0_2, f2436_done_r8_0_3_0_3, f2436_done_r8_0_3_0_4]
def f2436_state_r8_0_3_1_0_0 : CutState := ⟨13,[9218,8705,4610,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[146,274]),(false,[2082]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[548]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_3_1_0_0 : frontier 4 1 f2436_state_r8_0_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_0_0 : cutEval 4 f2436_state_r8_0_3_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_1_0_0]
  rfl
end ShanDenseSearch
