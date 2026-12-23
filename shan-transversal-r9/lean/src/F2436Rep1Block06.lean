import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_2_0_1_0 : CutState := ⟨13,[9217,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_2_0_1_0 : frontier 4 3 f2436_state_r1_0_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_1_0 : cutEval 4 f2436_state_r1_0_2_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_2_0_1_0]
  rfl
def f2436_state_r1_0_2_0_1_1 : CutState := ⟨13,[9218,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_0_2_0_1_1 : frontier 4 1 f2436_state_r1_0_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_1_1 : cutEval 4 f2436_state_r1_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_0_1_1]
  rfl
def f2436_state_r1_0_2_0_1_2 : CutState := ⟨13,[9232,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r1_0_2_0_1_2 : frontier 4 5 f2436_state_r1_0_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_1_2 : cutEval 4 f2436_state_r1_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_0_1_2]
  rfl
def f2436_state_r1_0_2_0_1_3 : CutState := ⟨13,[9248,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r1_0_2_0_1_3 : frontier 4 5 f2436_state_r1_0_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_1_3 : cutEval 4 f2436_state_r1_0_2_0_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_0_1_3]
  rfl
def f2436_state_r1_0_2_0_1_4 : CutState := ⟨13,[8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_0_2_0_1_4 : frontier 4 1 f2436_state_r1_0_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_1_4 : cutEval 4 f2436_state_r1_0_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_0_1_4]
  rfl
def f2436_state_r1_0_2_0_1 : CutState := ⟨14,[8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_0_2_0_1 : frontier 4 1 f2436_state_r1_0_2_0_1 = [f2436_state_r1_0_2_0_1_0, f2436_state_r1_0_2_0_1_1, f2436_state_r1_0_2_0_1_2, f2436_state_r1_0_2_0_1_3, f2436_state_r1_0_2_0_1_4] := by decide +kernel
theorem f2436_done_r1_0_2_0_1 : cutEval 4 f2436_state_r1_0_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_0_1]
  simp [f2436_done_r1_0_2_0_1_0, f2436_done_r1_0_2_0_1_1, f2436_done_r1_0_2_0_1_2, f2436_done_r1_0_2_0_1_3, f2436_done_r1_0_2_0_1_4]
def f2436_state_r1_0_2_0_2_0 : CutState := ⟨13,[9217,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r1_0_2_0_2_0 : frontier 4 5 f2436_state_r1_0_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_2_0 : cutEval 4 f2436_state_r1_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_0_2_0]
  rfl
def f2436_state_r1_0_2_0_2_1 : CutState := ⟨13,[9218,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044]),(false,[548,1060,8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r1_0_2_0_2_1 : frontier 4 4 f2436_state_r1_0_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r1_0_2_0_2_1 : cutEval 4 f2436_state_r1_0_2_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_0_2_0_2_1]
  rfl
end ShanDenseSearch
