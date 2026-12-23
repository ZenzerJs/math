import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block35
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_1_1_0_1_3 : CutState := ⟨11,[2065,8720,4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,1104]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r16_1_2_1_1_0_1_3 : frontier 4 3 f2436_state_r16_1_2_1_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0_1_3 : cutEval 4 f2436_state_r16_1_2_1_1_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_1_0_1_3]
  rfl
def f2436_state_r16_1_2_1_1_0_1_4 : CutState := ⟨11,[8720,4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_1_0_1_4 : frontier 4 3 f2436_state_r16_1_2_1_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0_1_4 : cutEval 4 f2436_state_r16_1_2_1_1_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_1_0_1_4]
  rfl
def f2436_state_r16_1_2_1_1_0_1 : CutState := ⟨12,[8720,4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_1_0_1 : frontier 4 1 f2436_state_r16_1_2_1_1_0_1 = [f2436_state_r16_1_2_1_1_0_1_0, f2436_state_r16_1_2_1_1_0_1_1, f2436_state_r16_1_2_1_1_0_1_2, f2436_state_r16_1_2_1_1_0_1_3, f2436_state_r16_1_2_1_1_0_1_4] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0_1 : cutEval 4 f2436_state_r16_1_2_1_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1_0_1]
  simp [f2436_done_r16_1_2_1_1_0_1_0, f2436_done_r16_1_2_1_1_0_1_1, f2436_done_r16_1_2_1_1_0_1_2, f2436_done_r16_1_2_1_1_0_1_3, f2436_done_r16_1_2_1_1_0_1_4]
def f2436_state_r16_1_2_1_1_0_2 : CutState := ⟨12,[8736,4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,4108]),(false,[8212]),(false,[164,292,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r16_1_2_1_1_0_2 : frontier 4 5 f2436_state_r16_1_2_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0_2 : cutEval 4 f2436_state_r16_1_2_1_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_1_2_1_1_0_2]
  rfl
def f2436_state_r16_1_2_1_1_0_3 : CutState := ⟨12,[4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_1_0_3 : frontier 4 1 f2436_state_r16_1_2_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0_3 : cutEval 4 f2436_state_r16_1_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1_0_3]
  rfl
def f2436_state_r16_1_2_1_1_0 : CutState := ⟨13,[4609,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_1_0 : frontier 4 1 f2436_state_r16_1_2_1_1_0 = [f2436_state_r16_1_2_1_1_0_0, f2436_state_r16_1_2_1_1_0_1, f2436_state_r16_1_2_1_1_0_2, f2436_state_r16_1_2_1_1_0_3] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_0 : cutEval 4 f2436_state_r16_1_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1_0]
  simp [f2436_done_r16_1_2_1_1_0_0, f2436_done_r16_1_2_1_1_0_1, f2436_done_r16_1_2_1_1_0_2, f2436_done_r16_1_2_1_1_0_3]
def f2436_state_r16_1_2_1_1_1 : CutState := ⟨13,[4610,2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[]),(false,[]),(false,[]),(false,[140,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_1_2_1_1_1 : frontier 4 1 f2436_state_r16_1_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_1 : cutEval 4 f2436_state_r16_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1_1]
  rfl
def f2436_state_r16_1_2_1_1_2 : CutState := ⟨13,[2564,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_1_2_1_1_2 : frontier 4 1 f2436_state_r16_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_1_2 : cutEval 4 f2436_state_r16_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_1_2]
  rfl
end ShanDenseSearch
