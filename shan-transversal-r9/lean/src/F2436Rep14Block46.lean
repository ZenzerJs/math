import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_1_0_0 : CutState := ⟨13,[8706,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_0_0 : frontier 4 2 f2436_state_r14_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_0 : cutEval 4 f2436_state_r14_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_2_1_0_0]
  rfl
def f2436_state_r14_1_2_1_0_1_0 : CutState := ⟨12,[10241,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_1_2_1_0_1_0 : frontier 4 3 f2436_state_r14_1_2_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_0 : cutEval 4 f2436_state_r14_1_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_0_1_0]
  rfl
def f2436_state_r14_1_2_1_0_1_1_0 : CutState := ⟨11,[145,10256,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276,4116]),(false,[292,2084]),(false,[2116]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_1_0 : frontier 4 3 f2436_state_r14_1_2_1_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_1_0 : cutEval 4 f2436_state_r14_1_2_1_0_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_0_1_1_0]
  rfl
def f2436_state_r14_1_2_1_0_1_1_1 : CutState := ⟨11,[273,10256,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081,8225]),(false,[138]),(false,[530,1042]),(false,[8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,4116]),(false,[292]),(false,[4164]),(false,[208,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_1_1 : frontier 4 3 f2436_state_r14_1_2_1_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_1_1 : cutEval 4 f2436_state_r14_1_2_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_2_1_0_1_1_1]
  rfl
def f2436_state_r14_1_2_1_0_1_1_2 : CutState := ⟨11,[1041,10256,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,8225]),(false,[138,4106]),(false,[530]),(false,[8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[208]),(false,[8288])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_1_2 : frontier 4 4 f2436_state_r14_1_2_1_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_1_2 : cutEval 4 f2436_state_r14_1_2_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_1_1_2]
  rfl
def f2436_state_r14_1_2_1_0_1_1_3 : CutState := ⟨11,[10256,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_2_1_0_1_1_3 : frontier 4 4 f2436_state_r14_1_2_1_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_1_3 : cutEval 4 f2436_state_r14_1_2_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_1_1_3]
  rfl
def f2436_state_r14_1_2_1_0_1_1 : CutState := ⟨12,[10256,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042]),(false,[8226]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_2_1_0_1_1 : frontier 4 1 f2436_state_r14_1_2_1_0_1_1 = [f2436_state_r14_1_2_1_0_1_1_0, f2436_state_r14_1_2_1_0_1_1_1, f2436_state_r14_1_2_1_0_1_1_2, f2436_state_r14_1_2_1_0_1_1_3] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_1 : cutEval 4 f2436_state_r14_1_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_0_1_1]
  simp [f2436_done_r14_1_2_1_0_1_1_0, f2436_done_r14_1_2_1_0_1_1_1, f2436_done_r14_1_2_1_0_1_1_2, f2436_done_r14_1_2_1_0_1_1_3]
def f2436_state_r14_1_2_1_0_1_2_0 : CutState := ⟨11,[145,10272,8708,4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057]),(false,[138,4106]),(false,[8210]),(false,[546,1058]),(false,[1090]),(false,[140,2060,4108]),(false,[276,2068]),(false,[164,292]),(false,[2116]),(false,[8272]),(false,[224])],0,10⟩
theorem f2436_children_r14_1_2_1_0_1_2_0 : frontier 4 4 f2436_state_r14_1_2_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_0_1_2_0 : cutEval 4 f2436_state_r14_1_2_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_0_1_2_0]
  rfl
end ShanDenseSearch
