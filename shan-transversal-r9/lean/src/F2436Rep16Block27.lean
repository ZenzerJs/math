import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_4_1_2_0_0_2 : CutState := ⟨11,[8209,8706,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[1044]),(false,[548]),(false,[]),(false,[1104]),(false,[608,4192])],0,10⟩
theorem f2436_children_r16_0_4_1_2_0_0_2 : frontier 4 3 f2436_state_r16_0_4_1_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_0_2 : cutEval 4 f2436_state_r16_0_4_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_4_1_2_0_0_2]
  rfl
def f2436_state_r16_0_4_1_2_0_0_3 : CutState := ⟨11,[8706,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_0_4_1_2_0_0_3 : frontier 4 1 f2436_state_r16_0_4_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_0_3 : cutEval 4 f2436_state_r16_0_4_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_2_0_0_3]
  rfl
def f2436_state_r16_0_4_1_2_0_0 : CutState := ⟨12,[8706,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_0_4_1_2_0_0 : frontier 4 1 f2436_state_r16_0_4_1_2_0_0 = [f2436_state_r16_0_4_1_2_0_0_0, f2436_state_r16_0_4_1_2_0_0_1, f2436_state_r16_0_4_1_2_0_0_2, f2436_state_r16_0_4_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_0 : cutEval 4 f2436_state_r16_0_4_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_2_0_0]
  simp [f2436_done_r16_0_4_1_2_0_0_0, f2436_done_r16_0_4_1_2_0_0_1, f2436_done_r16_0_4_1_2_0_0_2, f2436_done_r16_0_4_1_2_0_0_3]
def f2436_state_r16_0_4_1_2_0_1 : CutState := ⟨12,[8708,4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_0_4_1_2_0_1 : frontier 4 5 f2436_state_r16_0_4_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_1 : cutEval 4 f2436_state_r16_0_4_1_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_4_1_2_0_1]
  rfl
def f2436_state_r16_0_4_1_2_0_2 : CutState := ⟨12,[4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,4192])],1,11⟩
theorem f2436_children_r16_0_4_1_2_0_2 : frontier 4 1 f2436_state_r16_0_4_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0_2 : cutEval 4 f2436_state_r16_0_4_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_2_0_2]
  rfl
def f2436_state_r16_0_4_1_2_0 : CutState := ⟨13,[4609,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,4192])],1,11⟩
theorem f2436_children_r16_0_4_1_2_0 : frontier 4 1 f2436_state_r16_0_4_1_2_0 = [f2436_state_r16_0_4_1_2_0_0, f2436_state_r16_0_4_1_2_0_1, f2436_state_r16_0_4_1_2_0_2] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_0 : cutEval 4 f2436_state_r16_0_4_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_2_0]
  simp [f2436_done_r16_0_4_1_2_0_0, f2436_done_r16_0_4_1_2_0_1, f2436_done_r16_0_4_1_2_0_2]
def f2436_state_r16_0_4_1_2_1 : CutState := ⟨13,[4640,2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,1041,4113,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[146,1042]),(false,[2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,1044]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r16_0_4_1_2_1 : frontier 4 5 f2436_state_r16_0_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_1 : cutEval 4 f2436_state_r16_0_4_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_4_1_2_1]
  rfl
def f2436_state_r16_0_4_1_2_2 : CutState := ⟨13,[2576,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,4192])],2,11⟩
theorem f2436_children_r16_0_4_1_2_2 : frontier 4 1 f2436_state_r16_0_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_4_1_2_2 : cutEval 4 f2436_state_r16_0_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_4_1_2_2]
  rfl
end ShanDenseSearch
