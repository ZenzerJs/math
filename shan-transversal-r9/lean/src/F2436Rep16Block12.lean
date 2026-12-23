import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block11
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_1_1_1 : CutState := ⟨13,[4610,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_1_1_1 : frontier 4 4 f2436_state_r16_0_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_1 : cutEval 4 f2436_state_r16_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_1_1]
  rfl
def f2436_state_r16_0_2_1_1_2 : CutState := ⟨13,[2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_1_1_2 : frontier 4 1 f2436_state_r16_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_2 : cutEval 4 f2436_state_r16_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1_2]
  rfl
def f2436_state_r16_0_2_1_1 : CutState := ⟨14,[2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610]),(true,[8705,8706,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_1_1 : frontier 4 1 f2436_state_r16_0_2_1_1 = [f2436_state_r16_0_2_1_1_0, f2436_state_r16_0_2_1_1_1, f2436_state_r16_0_2_1_1_2] := by decide +kernel
theorem f2436_done_r16_0_2_1_1 : cutEval 4 f2436_state_r16_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_1]
  simp [f2436_done_r16_0_2_1_1_0, f2436_done_r16_0_2_1_1_1, f2436_done_r16_0_2_1_1_2]
def f2436_state_r16_0_2_1_2_0 : CutState := ⟨13,[4609,2576,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_0_2_1_2_0 : frontier 4 5 f2436_state_r16_0_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_2_0 : cutEval 4 f2436_state_r16_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_1_2_0]
  rfl
def f2436_state_r16_0_2_1_2_1 : CutState := ⟨13,[4610,2576,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_0_2_1_2_1 : frontier 4 5 f2436_state_r16_0_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_2_1 : cutEval 4 f2436_state_r16_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_1_2_1]
  rfl
def f2436_state_r16_0_2_1_2_2 : CutState := ⟨13,[4612,2576,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_0_2_1_2_2 : frontier 4 5 f2436_state_r16_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_2_2 : cutEval 4 f2436_state_r16_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_1_2_2]
  rfl
def f2436_state_r16_0_2_1_2_3 : CutState := ⟨13,[2576,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[])],2,11⟩
theorem f2436_children_r16_0_2_1_2_3 : frontier 4 1 f2436_state_r16_0_2_1_2_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_2_3 : cutEval 4 f2436_state_r16_0_2_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_2_3]
  rfl
def f2436_state_r16_0_2_1_2 : CutState := ⟨14,[2576,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8736]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[])],2,11⟩
theorem f2436_children_r16_0_2_1_2 : frontier 4 1 f2436_state_r16_0_2_1_2 = [f2436_state_r16_0_2_1_2_0, f2436_state_r16_0_2_1_2_1, f2436_state_r16_0_2_1_2_2, f2436_state_r16_0_2_1_2_3] := by decide +kernel
theorem f2436_done_r16_0_2_1_2 : cutEval 4 f2436_state_r16_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_2]
  simp [f2436_done_r16_0_2_1_2_0, f2436_done_r16_0_2_1_2_1, f2436_done_r16_0_2_1_2_2, f2436_done_r16_0_2_1_2_3]
end ShanDenseSearch
