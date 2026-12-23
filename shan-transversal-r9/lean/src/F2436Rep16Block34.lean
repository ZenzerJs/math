import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_2_1_0_1_1 : CutState := ⟨12,[8720,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[578,4162]),(false,[140,2060]),(false,[148,276,2068]),(false,[8228]),(false,[2116]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_1_2_1_0_1_1 : frontier 4 4 f2436_state_r16_1_2_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_1 : cutEval 4 f2436_state_r16_1_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_2_1_0_1_1]
  rfl
def f2436_state_r16_1_2_1_0_1_2_0 : CutState := ⟨11,[145,8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,4129]),(false,[138,4106]),(false,[530,1042]),(false,[162,4130]),(false,[578,4162]),(false,[140]),(false,[8212]),(false,[164,292,2084]),(false,[]),(false,[1104,8272]),(false,[224])],0,10⟩
theorem f2436_children_r16_1_2_1_0_1_2_0 : frontier 4 3 f2436_state_r16_1_2_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_0 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_0_1_2_0]
  rfl
def f2436_state_r16_1_2_1_0_1_2_1 : CutState := ⟨11,[273,8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138]),(false,[530,1042]),(false,[162,1058,4130]),(false,[578]),(false,[140,2060]),(false,[8212]),(false,[164,292]),(false,[]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r16_1_2_1_0_1_2_1 : frontier 4 2 f2436_state_r16_1_2_1_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_1 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_1_2_1_0_1_2_1]
  rfl
def f2436_state_r16_1_2_1_0_1_2_2 : CutState := ⟨11,[1041,8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,4106]),(false,[530]),(false,[1058,4130]),(false,[578,4162]),(false,[2060]),(false,[8212]),(false,[164,292,2084]),(false,[2116]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_0_1_2_2 : frontier 4 2 f2436_state_r16_1_2_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_2 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_1_2_1_0_1_2_2]
  rfl
def f2436_state_r16_1_2_1_0_1_2_3 : CutState := ⟨11,[4113,8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[4162]),(false,[2060]),(false,[8212]),(false,[292,2084]),(false,[2116]),(false,[1104,8272]),(false,[1120])],0,10⟩
theorem f2436_children_r16_1_2_1_0_1_2_3 : frontier 4 3 f2436_state_r16_1_2_1_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_3 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_2_1_0_1_2_3]
  rfl
def f2436_state_r16_1_2_1_0_1_2_4 : CutState := ⟨11,[8209,8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,2060]),(false,[]),(false,[292,2084]),(false,[2116]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r16_1_2_1_0_1_2_4 : frontier 4 1 f2436_state_r16_1_2_1_0_1_2_4 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_4 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_0_1_2_4]
  rfl
def f2436_state_r16_1_2_1_0_1_2_5 : CutState := ⟨11,[8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,4129]),(false,[138,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,2060]),(false,[8212]),(false,[164,292,2084]),(false,[2116]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r16_1_2_1_0_1_2_5 : frontier 4 2 f2436_state_r16_1_2_1_0_1_2_5 = [] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2_5 : cutEval 4 f2436_state_r16_1_2_1_0_1_2_5 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_1_2_1_0_1_2_5]
  rfl
def f2436_state_r16_1_2_1_0_1_2 : CutState := ⟨12,[8736,4612,2561,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,2060]),(false,[8212]),(false,[164,292,2084]),(false,[2116]),(false,[1104,8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r16_1_2_1_0_1_2 : frontier 4 1 f2436_state_r16_1_2_1_0_1_2 = [f2436_state_r16_1_2_1_0_1_2_0, f2436_state_r16_1_2_1_0_1_2_1, f2436_state_r16_1_2_1_0_1_2_2, f2436_state_r16_1_2_1_0_1_2_3, f2436_state_r16_1_2_1_0_1_2_4, f2436_state_r16_1_2_1_0_1_2_5] := by decide +kernel
theorem f2436_done_r16_1_2_1_0_1_2 : cutEval 4 f2436_state_r16_1_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_2_1_0_1_2]
  simp [f2436_done_r16_1_2_1_0_1_2_0, f2436_done_r16_1_2_1_0_1_2_1, f2436_done_r16_1_2_1_0_1_2_2, f2436_done_r16_1_2_1_0_1_2_3, f2436_done_r16_1_2_1_0_1_2_4, f2436_done_r16_1_2_1_0_1_2_5]
end ShanDenseSearch
