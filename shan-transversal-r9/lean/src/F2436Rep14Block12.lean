import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block11
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_1_1_1_1_4 : CutState := ⟨11,[10256,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[1042]),(false,[8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,1044,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_1_1_1_1_4 : frontier 4 4 f2436_state_r14_0_2_1_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_1_4 : cutEval 4 f2436_state_r14_0_2_1_1_1_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_1_1_1_4]
  rfl
def f2436_state_r14_0_2_1_1_1_1 : CutState := ⟨12,[10256,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[1042]),(false,[8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,1044,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_1_1_1_1 : frontier 4 1 f2436_state_r14_0_2_1_1_1_1 = [f2436_state_r14_0_2_1_1_1_1_0, f2436_state_r14_0_2_1_1_1_1_1, f2436_state_r14_0_2_1_1_1_1_2, f2436_state_r14_0_2_1_1_1_1_3, f2436_state_r14_0_2_1_1_1_1_4] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_1 : cutEval 4 f2436_state_r14_0_2_1_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_1_1]
  simp [f2436_done_r14_0_2_1_1_1_1_0, f2436_done_r14_0_2_1_1_1_1_1, f2436_done_r14_0_2_1_1_1_1_2, f2436_done_r14_0_2_1_1_1_1_3, f2436_done_r14_0_2_1_1_1_1_4]
def f2436_state_r14_0_2_1_1_1_2_0 : CutState := ⟨11,[145,10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,4132]),(false,[]),(false,[8272]),(false,[224])],0,10⟩
theorem f2436_children_r14_0_2_1_1_1_2_0 : frontier 4 3 f2436_state_r14_0_2_1_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_0 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_1_1_2_0]
  rfl
def f2436_state_r14_0_2_1_1_1_2_1 : CutState := ⟨11,[529,10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[2060,4108]),(false,[2068]),(false,[164,1060]),(false,[2116]),(false,[8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_1_1_2_1 : frontier 4 4 f2436_state_r14_0_2_1_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_1 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_1_1_2_1]
  rfl
def f2436_state_r14_0_2_1_1_1_2_2 : CutState := ⟨11,[1041,10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[2060]),(false,[2068]),(false,[1060,4132]),(false,[]),(false,[8272]),(false,[1120])],0,10⟩
theorem f2436_children_r14_0_2_1_1_1_2_2 : frontier 4 3 f2436_state_r14_0_2_1_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_2 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_1_1_2_2]
  rfl
def f2436_state_r14_0_2_1_1_1_2_3 : CutState := ⟨11,[4113,10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_1_1_2_3 : frontier 4 4 f2436_state_r14_0_2_1_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_3 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_1_1_2_3]
  rfl
def f2436_state_r14_0_2_1_1_1_2_4 : CutState := ⟨11,[8209,10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,2058]),(false,[]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_0_2_1_1_1_2_4 : frontier 4 1 f2436_state_r14_0_2_1_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_4 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_1_1_2_4]
  rfl
def f2436_state_r14_0_2_1_1_1_2_5 : CutState := ⟨11,[10272,8708,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_1_1_2_5 : frontier 4 4 f2436_state_r14_0_2_1_1_1_2_5 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_1_1_2_5 : cutEval 4 f2436_state_r14_0_2_1_1_1_2_5 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_1_1_2_5]
  rfl
end ShanDenseSearch
