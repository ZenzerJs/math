import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block25
import F2436Rep6Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_3_2 : CutState := ⟨15,[8708,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_0_3_2 : frontier 4 1 f2436_state_r6_0_3_2 = [f2436_state_r6_0_3_2_0, f2436_state_r6_0_3_2_1, f2436_state_r6_0_3_2_2, f2436_state_r6_0_3_2_3, f2436_state_r6_0_3_2_4, f2436_state_r6_0_3_2_5] := by decide +kernel
theorem f2436_done_r6_0_3_2 : cutEval 4 f2436_state_r6_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_2]
  simp [f2436_done_r6_0_3_2_0, f2436_done_r6_0_3_2_1, f2436_done_r6_0_3_2_2, f2436_done_r6_0_3_2_3, f2436_done_r6_0_3_2_4, f2436_done_r6_0_3_2_5]
def f2436_state_r6_0_3_3_0 : CutState := ⟨14,[9217,8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_3_0 : frontier 4 5 f2436_state_r6_0_3_3_0 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_0 : cutEval 4 f2436_state_r6_0_3_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_3_0]
  rfl
def f2436_state_r6_0_3_3_1 : CutState := ⟨14,[9218,8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548]),(false,[324,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_3_1 : frontier 4 5 f2436_state_r6_0_3_3_1 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_1 : cutEval 4 f2436_state_r6_0_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_3_1]
  rfl
def f2436_state_r6_0_3_3_2 : CutState := ⟨14,[9220,8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_3_2 : frontier 4 5 f2436_state_r6_0_3_3_2 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_2 : cutEval 4 f2436_state_r6_0_3_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_3_2]
  rfl
def f2436_state_r6_0_3_3_3 : CutState := ⟨14,[9232,8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,4114]),(false,[546]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[548]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_3_3 : frontier 4 1 f2436_state_r6_0_3_3_3 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_3 : cutEval 4 f2436_state_r6_0_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_3_3]
  rfl
def f2436_state_r6_0_3_3_4 : CutState := ⟨14,[9248,8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244]),(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_3_4 : frontier 4 3 f2436_state_r6_0_3_3_4 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_4 : cutEval 4 f2436_state_r6_0_3_3_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_3_3_4]
  rfl
def f2436_state_r6_0_3_3_5 : CutState := ⟨14,[8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],3,11⟩
theorem f2436_children_r6_0_3_3_5 : frontier 4 1 f2436_state_r6_0_3_3_5 = [] := by decide +kernel
theorem f2436_done_r6_0_3_3_5 : cutEval 4 f2436_state_r6_0_3_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_3_5]
  rfl
def f2436_state_r6_0_3_3 : CutState := ⟨15,[8712,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],3,11⟩
theorem f2436_children_r6_0_3_3 : frontier 4 1 f2436_state_r6_0_3_3 = [f2436_state_r6_0_3_3_0, f2436_state_r6_0_3_3_1, f2436_state_r6_0_3_3_2, f2436_state_r6_0_3_3_3, f2436_state_r6_0_3_3_4, f2436_state_r6_0_3_3_5] := by decide +kernel
theorem f2436_done_r6_0_3_3 : cutEval 4 f2436_state_r6_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_3]
  simp [f2436_done_r6_0_3_3_0, f2436_done_r6_0_3_3_1, f2436_done_r6_0_3_3_2, f2436_done_r6_0_3_3_3, f2436_done_r6_0_3_3_4, f2436_done_r6_0_3_3_5]
end ShanDenseSearch
