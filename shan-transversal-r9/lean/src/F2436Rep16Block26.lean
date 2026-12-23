import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block25
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_4_1_0_2 : CutState := ⟨13,[2562,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_0_4_1_0_2 : frontier 4 1 f2436_state_r16_0_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_0_2 : cutEval 4 f2436_state_r16_0_4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_0_2]
  rfl
def f2436_state_r16_0_4_1_0 : CutState := ⟨14,[2562,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8708,8720]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_0_4_1_0 : frontier 4 1 f2436_state_r16_0_4_1_0 = [f2436_state_r16_0_4_1_0_0, f2436_state_r16_0_4_1_0_1, f2436_state_r16_0_4_1_0_2] := by decide +kernel
theorem f2436_done_r16_0_4_1_0 : cutEval 4 f2436_state_r16_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_0]
  simp [f2436_done_r16_0_4_1_0_0, f2436_done_r16_0_4_1_0_1, f2436_done_r16_0_4_1_0_2]
def f2436_state_r16_0_4_1_1_0 : CutState := ⟨13,[4609,2564,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8720]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],1,11⟩
theorem f2436_children_r16_0_4_1_1_0 : frontier 4 5 f2436_state_r16_0_4_1_1_0 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_1_0 : cutEval 4 f2436_state_r16_0_4_1_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_4_1_1_0]
  rfl
def f2436_state_r16_0_4_1_1_1 : CutState := ⟨13,[4640,2564,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[196,324,4164,8260]),(false,[1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r16_0_4_1_1_1 : frontier 4 2 f2436_state_r16_0_4_1_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_1_1 : cutEval 4 f2436_state_r16_0_4_1_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_0_4_1_1_1]
  rfl
def f2436_state_r16_0_4_1_1_2 : CutState := ⟨13,[2564,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_0_4_1_1_2 : frontier 4 1 f2436_state_r16_0_4_1_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_1_2 : cutEval 4 f2436_state_r16_0_4_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_1_2]
  rfl
def f2436_state_r16_0_4_1_1 : CutState := ⟨14,[2564,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8720]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],2,11⟩
theorem f2436_children_r16_0_4_1_1 : frontier 4 1 f2436_state_r16_0_4_1_1 = [f2436_state_r16_0_4_1_1_0, f2436_state_r16_0_4_1_1_1, f2436_state_r16_0_4_1_1_2] := by decide +kernel
theorem f2436_done_r16_0_4_1_1 : cutEval 4 f2436_state_r16_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_1]
  simp [f2436_done_r16_0_4_1_1_0, f2436_done_r16_0_4_1_1_1, f2436_done_r16_0_4_1_1_2]
def f2436_state_r16_0_4_1_2_0_0_0 : CutState := ⟨11,[145,8706,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266,2058,4106]),(false,[274,1042]),(false,[2082,4130]),(false,[194]),(false,[140,268,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608,4192])],0,10⟩
theorem f2436_children_r16_0_4_1_2_0_0_0 : frontier 4 4 f2436_state_r16_0_4_1_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_0_0 : cutEval 4 f2436_state_r16_0_4_1_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_4_1_2_0_0_0]
  rfl
def f2436_state_r16_0_4_1_2_0_0_1 : CutState := ⟨11,[1041,8706,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,2058,4106]),(false,[146,274]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[8212]),(false,[548]),(false,[]),(false,[8272]),(false,[608,4192])],0,10⟩
theorem f2436_children_r16_0_4_1_2_0_0_1 : frontier 4 4 f2436_state_r16_0_4_1_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_0_1 : cutEval 4 f2436_state_r16_0_4_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_0_4_1_2_0_0_1]
  rfl
end ShanDenseSearch
