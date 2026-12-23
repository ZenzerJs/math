import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_4_3_3_2_0_0 : CutState := ⟨11,[145,10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[276]),(false,[]),(false,[324]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r5_1_4_3_3_2_0_0 : frontier 4 1 f2436_state_r5_1_4_3_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0_0 : cutEval 4 f2436_state_r5_1_4_3_3_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_2_0_0]
  rfl
def f2436_state_r5_1_4_3_3_2_0_1 : CutState := ⟨11,[273,10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[148]),(false,[2084]),(false,[324,2116]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r5_1_4_3_3_2_0_1 : frontier 4 3 f2436_state_r5_1_4_3_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0_1 : cutEval 4 f2436_state_r5_1_4_3_3_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_3_3_2_0_1]
  rfl
def f2436_state_r5_1_4_3_3_2_0_2 : CutState := ⟨11,[1041,10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034,4106]),(false,[146,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[324,2116]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r5_1_4_3_3_2_0_2 : frontier 4 2 f2436_state_r5_1_4_3_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0_2 : cutEval 4 f2436_state_r5_1_4_3_3_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_1_4_3_3_2_0_2]
  rfl
def f2436_state_r5_1_4_3_3_2_0_3 : CutState := ⟨11,[4113,10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[2116]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r5_1_4_3_3_2_0_3 : frontier 4 3 f2436_state_r5_1_4_3_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0_3 : cutEval 4 f2436_state_r5_1_4_3_3_2_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_3_3_2_0_3]
  rfl
def f2436_state_r5_1_4_3_3_2_0_4 : CutState := ⟨11,[10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[324,2116]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r5_1_4_3_3_2_0_4 : frontier 4 3 f2436_state_r5_1_4_3_3_2_0_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0_4 : cutEval 4 f2436_state_r5_1_4_3_3_2_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_3_3_2_0_4]
  rfl
def f2436_state_r5_1_4_3_3_2_0 : CutState := ⟨12,[10241,9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,545,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[324,2116]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r5_1_4_3_3_2_0 : frontier 4 1 f2436_state_r5_1_4_3_3_2_0 = [f2436_state_r5_1_4_3_3_2_0_0, f2436_state_r5_1_4_3_3_2_0_1, f2436_state_r5_1_4_3_3_2_0_2, f2436_state_r5_1_4_3_3_2_0_3, f2436_state_r5_1_4_3_3_2_0_4] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_0 : cutEval 4 f2436_state_r5_1_4_3_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_2_0]
  simp [f2436_done_r5_1_4_3_3_2_0_0, f2436_done_r5_1_4_3_3_2_0_1, f2436_done_r5_1_4_3_3_2_0_2, f2436_done_r5_1_4_3_3_2_0_3, f2436_done_r5_1_4_3_3_2_0_4]
def f2436_state_r5_1_4_3_3_2_1 : CutState := ⟨12,[9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[194,578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r5_1_4_3_3_2_1 : frontier 4 1 f2436_state_r5_1_4_3_3_2_1 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2_1 : cutEval 4 f2436_state_r5_1_4_3_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_2_1]
  rfl
def f2436_state_r5_1_4_3_3_2 : CutState := ⟨13,[9220,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546]),(false,[194,578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r5_1_4_3_3_2 : frontier 4 1 f2436_state_r5_1_4_3_3_2 = [f2436_state_r5_1_4_3_3_2_0, f2436_state_r5_1_4_3_3_2_1] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_2 : cutEval 4 f2436_state_r5_1_4_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_2]
  simp [f2436_done_r5_1_4_3_3_2_0, f2436_done_r5_1_4_3_3_2_1]
end ShanDenseSearch
