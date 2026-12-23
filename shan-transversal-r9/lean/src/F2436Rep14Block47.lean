import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_1_0_1_2_1 : CutState := ⟨11,[273,10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060,4108]),(false,[2068]),(false,[164,292,4132]),(false,[]),(false,[8272]),(false,[224,1120])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_2_1 : frontier 4 4 f2436_state_r14_1_2_1_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_1 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_1_2_1]
  rfl
def f2436_state_r14_1_2_1_0_1_2_2 : CutState := ⟨11,[1041,10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_2_2 : frontier 4 2 f2436_state_r14_1_2_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_2 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_2_1_0_1_2_2]
  rfl
def f2436_state_r14_1_2_1_0_1_2_3 : CutState := ⟨11,[2065,10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[4106]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276]),(false,[164,4132]),(false,[2116,4164]),(false,[8272]),(false,[1120])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_2_3 : frontier 4 3 f2436_state_r14_1_2_1_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_3 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_0_1_2_3]
  rfl
def f2436_state_r14_1_2_1_0_1_2_4 : CutState := ⟨11,[8209,10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,4106]),(false,[]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276,2068]),(false,[292]),(false,[2116]),(false,[]),(false,[1120])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_2_4 : frontier 4 1 f2436_state_r14_1_2_1_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_4 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_1_2_4]
  rfl
def f2436_state_r14_1_2_1_0_1_2_5 : CutState := ⟨11,[10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,4106]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116,4164]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_1_2_1_0_1_2_5 : frontier 4 4 f2436_state_r14_1_2_1_0_1_2_5 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_5 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_5 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_1_2_5]
  rfl
def f2436_state_r14_1_2_1_0_1_2 : CutState := ⟨12,[10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057]),(false,[138,4106]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116,4164]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_1_2_1_0_1_2 : frontier 4 1 f2436_state_r14_1_2_1_0_1_2 = [f2436_state_r14_1_2_1_0_1_2_0, f2436_state_r14_1_2_1_0_1_2_1, f2436_state_r14_1_2_1_0_1_2_2, f2436_state_r14_1_2_1_0_1_2_3, f2436_state_r14_1_2_1_0_1_2_4, f2436_state_r14_1_2_1_0_1_2_5] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2 : cutEval 4 f2436_state_r14_1_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_1_2]
  simp [f2436_done_r14_1_2_1_0_1_2_0, f2436_done_r14_1_2_1_0_1_2_1, f2436_done_r14_1_2_1_0_1_2_2, f2436_done_r14_1_2_1_0_1_2_3, f2436_done_r14_1_2_1_0_1_2_4, f2436_done_r14_1_2_1_0_1_2_5]
def f2436_state_r14_1_2_1_0_1_3 : CutState := ⟨12,[8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_0_1_3 : frontier 4 1 f2436_state_r14_1_2_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_3 : cutEval 4 f2436_state_r14_1_2_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_1_3]
  rfl
def f2436_state_r14_1_2_1_0_1 : CutState := ⟨13,[8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_0_1 : frontier 4 1 f2436_state_r14_1_2_1_0_1 = [f2436_state_r14_1_2_1_0_1_0, f2436_state_r14_1_2_1_0_1_1, f2436_state_r14_1_2_1_0_1_2, f2436_state_r14_1_2_1_0_1_3] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1 : cutEval 4 f2436_state_r14_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_1]
  simp [f2436_done_r14_1_2_1_0_1_0, f2436_done_r14_1_2_1_0_1_1, f2436_done_r14_1_2_1_0_1_2, f2436_done_r14_1_2_1_0_1_3]
end ShanDenseSearch
