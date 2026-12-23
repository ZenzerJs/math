import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block08
import F2436Rep16Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_1_0_0 : CutState := ⟨13,[4609,2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_1_0_0 : frontier 4 1 f2436_state_r16_0_2_1_0_0 = [f2436_state_r16_0_2_1_0_0_0, f2436_state_r16_0_2_1_0_0_1, f2436_state_r16_0_2_1_0_0_2, f2436_state_r16_0_2_1_0_0_3] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_0 : cutEval 4 f2436_state_r16_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_0_0]
  simp [f2436_done_r16_0_2_1_0_0_0, f2436_done_r16_0_2_1_0_0_1, f2436_done_r16_0_2_1_0_0_2, f2436_done_r16_0_2_1_0_0_3]
def f2436_state_r16_0_2_1_0_1 : CutState := ⟨13,[4612,2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,2060]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_1_0_1 : frontier 4 4 f2436_state_r16_0_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_1 : cutEval 4 f2436_state_r16_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_0_1]
  rfl
def f2436_state_r16_0_2_1_0_2 : CutState := ⟨13,[2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_1_0_2 : frontier 4 1 f2436_state_r16_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_0_2 : cutEval 4 f2436_state_r16_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_0_2]
  rfl
def f2436_state_r16_0_2_1_0 : CutState := ⟨14,[2562,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4612]),(true,[8705,8708,8720,8736]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r16_0_2_1_0 : frontier 4 1 f2436_state_r16_0_2_1_0 = [f2436_state_r16_0_2_1_0_0, f2436_state_r16_0_2_1_0_1, f2436_state_r16_0_2_1_0_2] := by decide +kernel
theorem f2436_done_r16_0_2_1_0 : cutEval 4 f2436_state_r16_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_1_0]
  simp [f2436_done_r16_0_2_1_0_0, f2436_done_r16_0_2_1_0_1, f2436_done_r16_0_2_1_0_2]
def f2436_state_r16_0_2_1_1_0_0 : CutState := ⟨12,[8706,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,4108]),(false,[1044,8212]),(false,[1060,8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r16_0_2_1_1_0_0 : frontier 4 5 f2436_state_r16_0_2_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_0 : cutEval 4 f2436_state_r16_0_2_1_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_1_1_0_0]
  rfl
def f2436_state_r16_0_2_1_1_0_1_0 : CutState := ⟨11,[145,8720,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114]),(false,[140,4108]),(false,[276,1044,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r16_0_2_1_1_0_1_0 : frontier 4 4 f2436_state_r16_0_2_1_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_1_0 : cutEval 4 f2436_state_r16_0_2_1_1_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_1_0_1_0]
  rfl
def f2436_state_r16_0_2_1_1_0_1_1 : CutState := ⟨11,[1041,8720,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114]),(false,[140,4108]),(false,[148,276,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[208]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r16_0_2_1_1_0_1_1 : frontier 4 3 f2436_state_r16_0_2_1_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_1_1 : cutEval 4 f2436_state_r16_0_2_1_1_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_1_1_0_1_1]
  rfl
def f2436_state_r16_0_2_1_1_0_1_2 : CutState := ⟨11,[8720,4609,2564,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,4108]),(false,[148,276,1044,4116]),(false,[1060,8228]),(false,[196,4164]),(false,[208,1104]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r16_0_2_1_1_0_1_2 : frontier 4 4 f2436_state_r16_0_2_1_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_1_1_0_1_2 : cutEval 4 f2436_state_r16_0_2_1_1_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_2_1_1_0_1_2]
  rfl
end ShanDenseSearch
