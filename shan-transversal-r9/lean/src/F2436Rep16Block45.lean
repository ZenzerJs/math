import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_1_4_1_2_0_1_3 : CutState := ⟨11,[8209,8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[1042]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[2116]),(false,[1104]),(false,[608])],0,10⟩
theorem f2436_children_r16_1_4_1_2_0_1_3 : frontier 4 4 f2436_state_r16_1_4_1_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1_3 : cutEval 4 f2436_state_r16_1_4_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r16_1_4_1_2_0_1_3]
  rfl
def f2436_state_r16_1_4_1_2_0_1_4 : CutState := ⟨11,[8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_1_4_1_2_0_1_4 : frontier 4 3 f2436_state_r16_1_4_1_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1_4 : cutEval 4 f2436_state_r16_1_4_1_2_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_1_4_1_2_0_1_4]
  rfl
def f2436_state_r16_1_4_1_2_0_1 : CutState := ⟨12,[8708,4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,4192])],0,11⟩
theorem f2436_children_r16_1_4_1_2_0_1 : frontier 4 1 f2436_state_r16_1_4_1_2_0_1 = [f2436_state_r16_1_4_1_2_0_1_0, f2436_state_r16_1_4_1_2_0_1_1, f2436_state_r16_1_4_1_2_0_1_2, f2436_state_r16_1_4_1_2_0_1_3, f2436_state_r16_1_4_1_2_0_1_4] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_1 : cutEval 4 f2436_state_r16_1_4_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_0_1]
  simp [f2436_done_r16_1_4_1_2_0_1_0, f2436_done_r16_1_4_1_2_0_1_1, f2436_done_r16_1_4_1_2_0_1_2, f2436_done_r16_1_4_1_2_0_1_3, f2436_done_r16_1_4_1_2_0_1_4]
def f2436_state_r16_1_4_1_2_0_2 : CutState := ⟨12,[4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,4192])],1,11⟩
theorem f2436_children_r16_1_4_1_2_0_2 : frontier 4 1 f2436_state_r16_1_4_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0_2 : cutEval 4 f2436_state_r16_1_4_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_0_2]
  rfl
def f2436_state_r16_1_4_1_2_0 : CutState := ⟨13,[4609,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,4192])],1,11⟩
theorem f2436_children_r16_1_4_1_2_0 : frontier 4 1 f2436_state_r16_1_4_1_2_0 = [f2436_state_r16_1_4_1_2_0_0, f2436_state_r16_1_4_1_2_0_1, f2436_state_r16_1_4_1_2_0_2] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_0 : cutEval 4 f2436_state_r16_1_4_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_0]
  simp [f2436_done_r16_1_4_1_2_0_0, f2436_done_r16_1_4_1_2_0_1, f2436_done_r16_1_4_1_2_0_2]
def f2436_state_r16_1_4_1_2_1 : CutState := ⟨13,[4640,2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,273,1041,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r16_1_4_1_2_1 : frontier 4 1 f2436_state_r16_1_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_1 : cutEval 4 f2436_state_r16_1_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_1]
  rfl
def f2436_state_r16_1_4_1_2_2 : CutState := ⟨13,[2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,4192])],2,11⟩
theorem f2436_children_r16_1_4_1_2_2 : frontier 4 1 f2436_state_r16_1_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r16_1_4_1_2_2 : cutEval 4 f2436_state_r16_1_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2_2]
  rfl
def f2436_state_r16_1_4_1_2 : CutState := ⟨14,[2576,1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,4192])],2,11⟩
theorem f2436_children_r16_1_4_1_2 : frontier 4 1 f2436_state_r16_1_4_1_2 = [f2436_state_r16_1_4_1_2_0, f2436_state_r16_1_4_1_2_1, f2436_state_r16_1_4_1_2_2] := by decide +kernel
theorem f2436_done_r16_1_4_1_2 : cutEval 4 f2436_state_r16_1_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_1_4_1_2]
  simp [f2436_done_r16_1_4_1_2_0, f2436_done_r16_1_4_1_2_1, f2436_done_r16_1_4_1_2_2]
end ShanDenseSearch
