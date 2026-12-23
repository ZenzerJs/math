import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block36
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_1_1 : CutState := ⟨14,[2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610]),(true,[8705,8706,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_1_2_1_1 : frontier 4 1 f2436_state_r16_1_2_1_1 = [f2436_state_r16_1_2_1_1_0, f2436_state_r16_1_2_1_1_1, f2436_state_r16_1_2_1_1_2] := by decide +kernel
theorem f2436_done_r16_1_2_1_1 : cutEval 4 f2436_state_r16_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1]
  simp [f2436_done_r16_1_2_1_1_0, f2436_done_r16_1_2_1_1_1, f2436_done_r16_1_2_1_1_2]
def f2436_state_r16_1_2_1_2_0_0 : CutState := ⟨12,[8706,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[]),(false,[]),(false,[208,1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_0_0 : frontier 4 1 f2436_state_r16_1_2_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_0 : cutEval 4 f2436_state_r16_1_2_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_0_0]
  rfl
def f2436_state_r16_1_2_1_2_0_1_0 : CutState := ⟨11,[145,8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,2081,8225]),(false,[138,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[276,4116]),(false,[2084]),(false,[2116]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_2_0_1_0 : frontier 4 4 f2436_state_r16_1_2_1_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1_0 : cutEval 4 f2436_state_r16_1_2_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_2_0_1_0]
  rfl
def f2436_state_r16_1_2_1_2_0_1_1 : CutState := ⟨11,[273,8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081,8225]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,4116]),(false,[4132]),(false,[4164]),(false,[208,1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_2_0_1_1 : frontier 4 2 f2436_state_r16_1_2_1_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1_1 : cutEval 4 f2436_state_r16_1_2_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_1_2_1_2_0_1_1]
  rfl
def f2436_state_r16_1_2_1_2_0_1_2 : CutState := ⟨11,[1041,8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,8225]),(false,[138,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,8272]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_2_0_1_2 : frontier 4 3 f2436_state_r16_1_2_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1_2 : cutEval 4 f2436_state_r16_1_2_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_2_0_1_2]
  rfl
def f2436_state_r16_1_2_1_2_0_1_3 : CutState := ⟨11,[8209,8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081]),(false,[138,4106]),(false,[1042]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[2084]),(false,[2116]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_2_0_1_3 : frontier 4 3 f2436_state_r16_1_2_1_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1_3 : cutEval 4 f2436_state_r16_1_2_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_2_0_1_3]
  rfl
def f2436_state_r16_1_2_1_2_0_1_4 : CutState := ⟨11,[8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_0_1_4 : frontier 4 1 f2436_state_r16_1_2_1_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1_4 : cutEval 4 f2436_state_r16_1_2_1_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_0_1_4]
  rfl
def f2436_state_r16_1_2_1_2_0_1 : CutState := ⟨12,[8708,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_0_1 : frontier 4 1 f2436_state_r16_1_2_1_2_0_1 = [f2436_state_r16_1_2_1_2_0_1_0, f2436_state_r16_1_2_1_2_0_1_1, f2436_state_r16_1_2_1_2_0_1_2, f2436_state_r16_1_2_1_2_0_1_3, f2436_state_r16_1_2_1_2_0_1_4] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_1 : cutEval 4 f2436_state_r16_1_2_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_0_1]
  simp [f2436_done_r16_1_2_1_2_0_1_0, f2436_done_r16_1_2_1_2_0_1_1, f2436_done_r16_1_2_1_2_0_1_2, f2436_done_r16_1_2_1_2_0_1_3, f2436_done_r16_1_2_1_2_0_1_4]
end ShanDenseSearch
