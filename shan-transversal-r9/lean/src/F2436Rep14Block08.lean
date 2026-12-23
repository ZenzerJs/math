import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_0_2_3 : CutState := ⟨12,[8720,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_1_0_2_3 : frontier 4 1 f2436_state_r14_0_2_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_2_3 : cutEval 4 f2436_state_r14_0_2_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_2_3]
  rfl
def f2436_state_r14_0_2_1_0_2 : CutState := ⟨13,[8720,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_1_0_2 : frontier 4 1 f2436_state_r14_0_2_1_0_2 = [f2436_state_r14_0_2_1_0_2_0, f2436_state_r14_0_2_1_0_2_1, f2436_state_r14_0_2_1_0_2_2, f2436_state_r14_0_2_1_0_2_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_2 : cutEval 4 f2436_state_r14_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_2]
  simp [f2436_done_r14_0_2_1_0_2_0, f2436_done_r14_0_2_1_0_2_1, f2436_done_r14_0_2_1_0_2_2, f2436_done_r14_0_2_1_0_2_3]
def f2436_state_r14_0_2_1_0_3_0_0 : CutState := ⟨11,[145,10242,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,4106]),(false,[530,1042]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,4108]),(false,[8212]),(false,[2084]),(false,[]),(false,[1104,8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_0_0 : frontier 4 3 f2436_state_r14_0_2_1_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_0_0 : cutEval 4 f2436_state_r14_0_2_1_0_3_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_3_0_0]
  rfl
def f2436_state_r14_0_2_1_0_3_0_1 : CutState := ⟨11,[1041,10242,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,4106]),(false,[530]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,2060]),(false,[8212]),(false,[292,2084]),(false,[2116]),(false,[8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_0_1 : frontier 4 4 f2436_state_r14_0_2_1_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_0_1 : cutEval 4 f2436_state_r14_0_2_1_0_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_3_0_1]
  rfl
def f2436_state_r14_0_2_1_0_3_0_2 : CutState := ⟨11,[8209,10242,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,4106]),(false,[530,1042]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,2060,4108]),(false,[]),(false,[292,2084]),(false,[2116]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_0_2 : frontier 4 3 f2436_state_r14_0_2_1_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_0_2 : cutEval 4 f2436_state_r14_0_2_1_0_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_3_0_2]
  rfl
def f2436_state_r14_0_2_1_0_3_0_3 : CutState := ⟨11,[10242,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,4106]),(false,[530,1042]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[292,2084]),(false,[2116]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_0_3_0_3 : frontier 4 4 f2436_state_r14_0_2_1_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_0_3 : cutEval 4 f2436_state_r14_0_2_1_0_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_3_0_3]
  rfl
def f2436_state_r14_0_2_1_0_3_0 : CutState := ⟨12,[10242,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,4106]),(false,[530,1042]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[292,2084]),(false,[2116]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_0_3_0 : frontier 4 1 f2436_state_r14_0_2_1_0_3_0 = [f2436_state_r14_0_2_1_0_3_0_0, f2436_state_r14_0_2_1_0_3_0_1, f2436_state_r14_0_2_1_0_3_0_2, f2436_state_r14_0_2_1_0_3_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_0 : cutEval 4 f2436_state_r14_0_2_1_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_3_0]
  simp [f2436_done_r14_0_2_1_0_3_0_0, f2436_done_r14_0_2_1_0_3_0_1, f2436_done_r14_0_2_1_0_3_0_2, f2436_done_r14_0_2_1_0_3_0_3]
def f2436_state_r14_0_2_1_0_3_1_0 : CutState := ⟨11,[145,10244,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,4106]),(false,[8210]),(false,[2082]),(false,[]),(false,[140,4108]),(false,[532,1044]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_1_0 : frontier 4 3 f2436_state_r14_0_2_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_1_0 : cutEval 4 f2436_state_r14_0_2_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_3_1_0]
  rfl
end ShanDenseSearch
