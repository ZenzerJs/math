import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block48
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_1_1_0 : CutState := ⟨13,[8705,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_1_0 : frontier 4 1 f2436_state_r14_1_2_1_1_0 = [f2436_state_r14_1_2_1_1_0_0, f2436_state_r14_1_2_1_1_0_1, f2436_state_r14_1_2_1_1_0_2, f2436_state_r14_1_2_1_1_0_3] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_0 : cutEval 4 f2436_state_r14_1_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_0]
  simp [f2436_done_r14_1_2_1_1_0_0, f2436_done_r14_1_2_1_1_0_1, f2436_done_r14_1_2_1_1_0_2, f2436_done_r14_1_2_1_1_0_3]
def f2436_state_r14_1_2_1_1_1_0_0 : CutState := ⟨11,[145,10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[164]),(false,[]),(false,[1104,8272]),(false,[224])],0,10⟩
theorem f2436_children_r14_1_2_1_1_1_0_0 : frontier 4 3 f2436_state_r14_1_2_1_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_0 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_1_1_0_0]
  rfl
def f2436_state_r14_1_2_1_1_1_0_1 : CutState := ⟨11,[273,10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,4132]),(false,[]),(false,[208,1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_1_2_1_1_1_0_1 : frontier 4 4 f2436_state_r14_1_2_1_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_1 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_1_1_0_1]
  rfl
def f2436_state_r14_1_2_1_1_1_0_2 : CutState := ⟨11,[529,10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084]),(false,[2116]),(false,[208,8272]),(false,[224,8288])],0,10⟩
theorem f2436_children_r14_1_2_1_1_1_0_2 : frontier 4 4 f2436_state_r14_1_2_1_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_2 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_1_1_0_2]
  rfl
def f2436_state_r14_1_2_1_1_1_0_3 : CutState := ⟨11,[1041,10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138]),(false,[8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[4132]),(false,[]),(false,[208,8272]),(false,[8288])],0,10⟩
theorem f2436_children_r14_1_2_1_1_1_0_3 : frontier 4 2 f2436_state_r14_1_2_1_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_3 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_2_1_1_1_0_3]
  rfl
def f2436_state_r14_1_2_1_1_1_0_4 : CutState := ⟨11,[4113,10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068]),(false,[2084,4132]),(false,[2116]),(false,[208,1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r14_1_2_1_1_1_0_4 : frontier 4 3 f2436_state_r14_1_2_1_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_4 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_1_1_0_4]
  rfl
def f2436_state_r14_1_2_1_1_1_0_5 : CutState := ⟨11,[10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_1_2_1_1_1_0_5 : frontier 4 3 f2436_state_r14_1_2_1_1_1_0_5 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0_5 : cutEval 4 f2436_state_r14_1_2_1_1_1_0_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_1_1_0_5]
  rfl
def f2436_state_r14_1_2_1_1_1_0 : CutState := ⟨12,[10241,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_1_2_1_1_1_0 : frontier 4 1 f2436_state_r14_1_2_1_1_1_0 = [f2436_state_r14_1_2_1_1_1_0_0, f2436_state_r14_1_2_1_1_1_0_1, f2436_state_r14_1_2_1_1_1_0_2, f2436_state_r14_1_2_1_1_1_0_3, f2436_state_r14_1_2_1_1_1_0_4, f2436_state_r14_1_2_1_1_1_0_5] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_0 : cutEval 4 f2436_state_r14_1_2_1_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_1_0]
  simp [f2436_done_r14_1_2_1_1_1_0_0, f2436_done_r14_1_2_1_1_1_0_1, f2436_done_r14_1_2_1_1_1_0_2, f2436_done_r14_1_2_1_1_1_0_3, f2436_done_r14_1_2_1_1_1_0_4, f2436_done_r14_1_2_1_1_1_0_5]
end ShanDenseSearch
