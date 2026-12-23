import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_2_3_0_2_2 : CutState := ⟨12,[8736,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_3_0_2_2 : frontier 4 1 f2436_state_r10_0_2_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_0_2_2 : cutEval 4 f2436_state_r10_0_2_3_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_3_0_2_2]
  rfl
def f2436_state_r10_0_2_3_0_2 : CutState := ⟨13,[8736,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_3_0_2 : frontier 4 1 f2436_state_r10_0_2_3_0_2 = [f2436_state_r10_0_2_3_0_2_0, f2436_state_r10_0_2_3_0_2_1, f2436_state_r10_0_2_3_0_2_2] := by decide +kernel
theorem f2436_done_r10_0_2_3_0_2 : cutEval 4 f2436_state_r10_0_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_3_0_2]
  simp [f2436_done_r10_0_2_3_0_2_0, f2436_done_r10_0_2_3_0_2_1, f2436_done_r10_0_2_3_0_2_2]
def f2436_state_r10_0_2_3_0_3 : CutState := ⟨13,[4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_2_3_0_3 : frontier 4 1 f2436_state_r10_0_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_0_3 : cutEval 4 f2436_state_r10_0_2_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_3_0_3]
  rfl
def f2436_state_r10_0_2_3_0 : CutState := ⟨14,[4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_2_3_0 : frontier 4 1 f2436_state_r10_0_2_3_0 = [f2436_state_r10_0_2_3_0_0, f2436_state_r10_0_2_3_0_1, f2436_state_r10_0_2_3_0_2, f2436_state_r10_0_2_3_0_3] := by decide +kernel
theorem f2436_done_r10_0_2_3_0 : cutEval 4 f2436_state_r10_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_3_0]
  simp [f2436_done_r10_0_2_3_0_0, f2436_done_r10_0_2_3_0_1, f2436_done_r10_0_2_3_0_2, f2436_done_r10_0_2_3_0_3]
def f2436_state_r10_0_2_3_1_0 : CutState := ⟨13,[8705,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_3_1_0 : frontier 4 5 f2436_state_r10_0_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_1_0 : cutEval 4 f2436_state_r10_0_2_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_3_1_0]
  rfl
def f2436_state_r10_0_2_3_1_1 : CutState := ⟨13,[8708,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_3_1_1 : frontier 4 2 f2436_state_r10_0_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_1_1 : cutEval 4 f2436_state_r10_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_0_2_3_1_1]
  rfl
def f2436_state_r10_0_2_3_1_2 : CutState := ⟨13,[8736,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[1044]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_3_1_2 : frontier 4 5 f2436_state_r10_0_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_1_2 : cutEval 4 f2436_state_r10_0_2_3_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_3_1_2]
  rfl
def f2436_state_r10_0_2_3_1_3 : CutState := ⟨13,[4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_2_3_1_3 : frontier 4 1 f2436_state_r10_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_3_1_3 : cutEval 4 f2436_state_r10_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_3_1_3]
  rfl
end ShanDenseSearch
