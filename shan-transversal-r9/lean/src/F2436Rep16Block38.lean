import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block37
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_1_2_0_2 : CutState := ⟨12,[8736,4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081]),(false,[138,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_0_2 : frontier 4 4 f2436_state_r16_1_2_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_2 : cutEval 4 f2436_state_r16_1_2_1_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_2_0_2]
  rfl
def f2436_state_r16_1_2_1_2_0_3 : CutState := ⟨12,[4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_1_2_1_2_0_3 : frontier 4 1 f2436_state_r16_1_2_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0_3 : cutEval 4 f2436_state_r16_1_2_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_0_3]
  rfl
def f2436_state_r16_1_2_1_2_0 : CutState := ⟨13,[4609,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_1_2_1_2_0 : frontier 4 1 f2436_state_r16_1_2_1_2_0 = [f2436_state_r16_1_2_1_2_0_0, f2436_state_r16_1_2_1_2_0_1, f2436_state_r16_1_2_1_2_0_2, f2436_state_r16_1_2_1_2_0_3] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_0 : cutEval 4 f2436_state_r16_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_0]
  simp [f2436_done_r16_1_2_1_2_0_0, f2436_done_r16_1_2_1_2_0_1, f2436_done_r16_1_2_1_2_0_2, f2436_done_r16_1_2_1_2_0_3]
def f2436_state_r16_1_2_1_2_1 : CutState := ⟨13,[4610,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_1_2_1_2_1 : frontier 4 1 f2436_state_r16_1_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_1 : cutEval 4 f2436_state_r16_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_1]
  rfl
def f2436_state_r16_1_2_1_2_2_0 : CutState := ⟨12,[8705,4612,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[578,1090]),(false,[140,2060]),(false,[148,276,8212]),(false,[2084]),(false,[8260]),(false,[208,1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_2_0 : frontier 4 4 f2436_state_r16_1_2_1_2_2_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_2_0 : cutEval 4 f2436_state_r16_1_2_1_2_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_2_2_0]
  rfl
def f2436_state_r16_1_2_1_2_2_1 : CutState := ⟨12,[8706,4612,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090,4162]),(false,[140,2060]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_2_1 : frontier 4 1 f2436_state_r16_1_2_1_2_2_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_2_1 : cutEval 4 f2436_state_r16_1_2_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_2_1]
  rfl
def f2436_state_r16_1_2_1_2_2_2 : CutState := ⟨12,[8736,4612,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,4106]),(false,[1042]),(false,[4130]),(false,[194,578,1090,4162]),(false,[140,2060]),(false,[8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[])],0,11⟩
theorem f2436_children_r16_1_2_1_2_2_2 : frontier 4 4 f2436_state_r16_1_2_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_2_2 : cutEval 4 f2436_state_r16_1_2_1_2_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_2_2_2]
  rfl
def f2436_state_r16_1_2_1_2_2_3 : CutState := ⟨12,[4612,2576,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,2060]),(false,[148,276,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,8272]),(false,[])],1,11⟩
theorem f2436_children_r16_1_2_1_2_2_3 : frontier 4 1 f2436_state_r16_1_2_1_2_2_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_2_2_3 : cutEval 4 f2436_state_r16_1_2_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_2_2_3]
  rfl
end ShanDenseSearch
