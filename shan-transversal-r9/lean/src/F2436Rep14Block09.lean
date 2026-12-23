import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_0_3_1_1 : CutState := ⟨11,[1041,10244,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,2058]),(false,[8210]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_1_1 : frontier 4 4 f2436_state_r14_0_2_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_1_1 : cutEval 4 f2436_state_r14_0_2_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_3_1_1]
  rfl
def f2436_state_r14_0_2_1_0_3_1_2 : CutState := ⟨11,[8209,10244,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058,4106]),(false,[]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_0_3_1_2 : frontier 4 3 f2436_state_r14_0_2_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_1_2 : cutEval 4 f2436_state_r14_0_2_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_3_1_2]
  rfl
def f2436_state_r14_0_2_1_0_3_1_3 : CutState := ⟨11,[10244,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058,4106]),(false,[8210]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_0_3_1_3 : frontier 4 4 f2436_state_r14_0_2_1_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_1_3 : cutEval 4 f2436_state_r14_0_2_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_3_1_3]
  rfl
def f2436_state_r14_0_2_1_0_3_1 : CutState := ⟨12,[10244,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[8210]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_0_3_1 : frontier 4 1 f2436_state_r14_0_2_1_0_3_1 = [f2436_state_r14_0_2_1_0_3_1_0, f2436_state_r14_0_2_1_0_3_1_1, f2436_state_r14_0_2_1_0_3_1_2, f2436_state_r14_0_2_1_0_3_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_1 : cutEval 4 f2436_state_r14_0_2_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_3_1]
  simp [f2436_done_r14_0_2_1_0_3_1_0, f2436_done_r14_0_2_1_0_3_1_1, f2436_done_r14_0_2_1_0_3_1_2, f2436_done_r14_0_2_1_0_3_1_3]
def f2436_state_r14_0_2_1_0_3_2 : CutState := ⟨12,[10256,8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530,1042]),(false,[290,2082]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044]),(false,[292,2084]),(false,[196,2116,4164]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r14_0_2_1_0_3_2 : frontier 4 3 f2436_state_r14_0_2_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_2 : cutEval 4 f2436_state_r14_0_2_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_3_2]
  rfl
def f2436_state_r14_0_2_1_0_3_3 : CutState := ⟨12,[8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_0_2_1_0_3_3 : frontier 4 1 f2436_state_r14_0_2_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3_3 : cutEval 4 f2436_state_r14_0_2_1_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_3_3]
  rfl
def f2436_state_r14_0_2_1_0_3 : CutState := ⟨13,[8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_0_2_1_0_3 : frontier 4 1 f2436_state_r14_0_2_1_0_3 = [f2436_state_r14_0_2_1_0_3_0, f2436_state_r14_0_2_1_0_3_1, f2436_state_r14_0_2_1_0_3_2, f2436_state_r14_0_2_1_0_3_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_3 : cutEval 4 f2436_state_r14_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_3]
  simp [f2436_done_r14_0_2_1_0_3_0, f2436_done_r14_0_2_1_0_3_1, f2436_done_r14_0_2_1_0_3_2, f2436_done_r14_0_2_1_0_3_3]
def f2436_state_r14_0_2_1_0_4 : CutState := ⟨13,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_1_0_4 : frontier 4 1 f2436_state_r14_0_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_4 : cutEval 4 f2436_state_r14_0_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_4]
  rfl
end ShanDenseSearch
