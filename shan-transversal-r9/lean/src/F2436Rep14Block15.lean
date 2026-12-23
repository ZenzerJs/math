import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block14
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_1_3_1_3 : CutState := ⟨11,[4113,10244,8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058]),(false,[8210]),(false,[2082]),(false,[2114,8258]),(false,[140,4108]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r14_0_2_1_1_3_1_3 : frontier 4 3 f2436_state_r14_0_2_1_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_1_3 : cutEval 4 f2436_state_r14_0_2_1_1_3_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_1_3_1_3]
  rfl
def f2436_state_r14_0_2_1_1_3_1_4 : CutState := ⟨11,[8209,10244,8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,2058]),(false,[]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,4108]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_1_3_1_4 : frontier 4 3 f2436_state_r14_0_2_1_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_1_4 : cutEval 4 f2436_state_r14_0_2_1_1_3_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_1_3_1_4]
  rfl
def f2436_state_r14_0_2_1_1_3_1_5 : CutState := ⟨11,[10244,8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,4108]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_1_3_1_5 : frontier 4 3 f2436_state_r14_0_2_1_1_3_1_5 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_1_5 : cutEval 4 f2436_state_r14_0_2_1_1_3_1_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_1_3_1_5]
  rfl
def f2436_state_r14_0_2_1_1_3_1 : CutState := ⟨12,[10244,8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,4108]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_1_3_1 : frontier 4 1 f2436_state_r14_0_2_1_1_3_1 = [f2436_state_r14_0_2_1_1_3_1_0, f2436_state_r14_0_2_1_1_3_1_1, f2436_state_r14_0_2_1_1_3_1_2, f2436_state_r14_0_2_1_1_3_1_3, f2436_state_r14_0_2_1_1_3_1_4, f2436_state_r14_0_2_1_1_3_1_5] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_1 : cutEval 4 f2436_state_r14_0_2_1_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_3_1]
  simp [f2436_done_r14_0_2_1_1_3_1_0, f2436_done_r14_0_2_1_1_3_1_1, f2436_done_r14_0_2_1_1_3_1_2, f2436_done_r14_0_2_1_1_3_1_3, f2436_done_r14_0_2_1_1_3_1_4, f2436_done_r14_0_2_1_1_3_1_5]
def f2436_state_r14_0_2_1_1_3_2 : CutState := ⟨12,[10256,8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,2058]),(false,[1042]),(false,[290,2082]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[532,1044]),(false,[2084]),(false,[2116,4164]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r14_0_2_1_1_3_2 : frontier 4 4 f2436_state_r14_0_2_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_2 : cutEval 4 f2436_state_r14_0_2_1_1_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_1_3_2]
  rfl
def f2436_state_r14_0_2_1_1_3_3 : CutState := ⟨12,[8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_0_2_1_1_3_3 : frontier 4 1 f2436_state_r14_0_2_1_1_3_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3_3 : cutEval 4 f2436_state_r14_0_2_1_1_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_3_3]
  rfl
def f2436_state_r14_0_2_1_1_3 : CutState := ⟨13,[8736,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_0_2_1_1_3 : frontier 4 1 f2436_state_r14_0_2_1_1_3 = [f2436_state_r14_0_2_1_1_3_0, f2436_state_r14_0_2_1_1_3_1, f2436_state_r14_0_2_1_1_3_2, f2436_state_r14_0_2_1_1_3_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_3 : cutEval 4 f2436_state_r14_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_3]
  simp [f2436_done_r14_0_2_1_1_3_0, f2436_done_r14_0_2_1_1_3_1, f2436_done_r14_0_2_1_1_3_2, f2436_done_r14_0_2_1_1_3_3]
def f2436_state_r14_0_2_1_1_4 : CutState := ⟨13,[4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_1_1_4 : frontier 4 1 f2436_state_r14_0_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_4 : cutEval 4 f2436_state_r14_0_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_4]
  rfl
end ShanDenseSearch
