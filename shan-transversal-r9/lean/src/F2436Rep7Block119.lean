import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block118
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_4_3_2_2_0 : CutState := ⟨12,[6145,9224,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,545,1057]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r7_1_4_3_2_2_0 : frontier 4 1 f2436_state_r7_1_4_3_2_2_0 = [f2436_state_r7_1_4_3_2_2_0_0, f2436_state_r7_1_4_3_2_2_0_1, f2436_state_r7_1_4_3_2_2_0_2, f2436_state_r7_1_4_3_2_2_0_3, f2436_state_r7_1_4_3_2_2_0_4] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_2_0 : cutEval 4 f2436_state_r7_1_4_3_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_2_0]
  simp [f2436_done_r7_1_4_3_2_2_0_0, f2436_done_r7_1_4_3_2_2_0_1, f2436_done_r7_1_4_3_2_2_0_2, f2436_done_r7_1_4_3_2_2_0_3, f2436_done_r7_1_4_3_2_2_0_4]
def f2436_state_r7_1_4_3_2_2_1 : CutState := ⟨12,[6148,9224,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r7_1_4_3_2_2_1 : frontier 4 1 f2436_state_r7_1_4_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_2_1 : cutEval 4 f2436_state_r7_1_4_3_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_2_1]
  rfl
def f2436_state_r7_1_4_3_2_2_2 : CutState := ⟨12,[6152,9224,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r7_1_4_3_2_2_2 : frontier 4 4 f2436_state_r7_1_4_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_2_2 : cutEval 4 f2436_state_r7_1_4_3_2_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_4_3_2_2_2]
  rfl
def f2436_state_r7_1_4_3_2_2_3 : CutState := ⟨12,[9224,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_3_2_2_3 : frontier 4 1 f2436_state_r7_1_4_3_2_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_2_3 : cutEval 4 f2436_state_r7_1_4_3_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_2_3]
  rfl
def f2436_state_r7_1_4_3_2_2 : CutState := ⟨13,[9224,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_3_2_2 : frontier 4 1 f2436_state_r7_1_4_3_2_2 = [f2436_state_r7_1_4_3_2_2_0, f2436_state_r7_1_4_3_2_2_1, f2436_state_r7_1_4_3_2_2_2, f2436_state_r7_1_4_3_2_2_3] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_2 : cutEval 4 f2436_state_r7_1_4_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_2]
  simp [f2436_done_r7_1_4_3_2_2_0, f2436_done_r7_1_4_3_2_2_1, f2436_done_r7_1_4_3_2_2_2, f2436_done_r7_1_4_3_2_2_3]
def f2436_state_r7_1_4_3_2_3 : CutState := ⟨13,[9232,8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,273,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[196,324,2116,4164]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_3_2_3 : frontier 4 1 f2436_state_r7_1_4_3_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_3 : cutEval 4 f2436_state_r7_1_4_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_3]
  rfl
def f2436_state_r7_1_4_3_2_4 : CutState := ⟨13,[8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_4_3_2_4 : frontier 4 1 f2436_state_r7_1_4_3_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_4_3_2_4 : cutEval 4 f2436_state_r7_1_4_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2_4]
  rfl
def f2436_state_r7_1_4_3_2 : CutState := ⟨14,[8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6145,6148,6152,6176]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_4_3_2 : frontier 4 1 f2436_state_r7_1_4_3_2 = [f2436_state_r7_1_4_3_2_0, f2436_state_r7_1_4_3_2_1, f2436_state_r7_1_4_3_2_2, f2436_state_r7_1_4_3_2_3, f2436_state_r7_1_4_3_2_4] := by decide +kernel
theorem f2436_done_r7_1_4_3_2 : cutEval 4 f2436_state_r7_1_4_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_3_2]
  simp [f2436_done_r7_1_4_3_2_0, f2436_done_r7_1_4_3_2_1, f2436_done_r7_1_4_3_2_2, f2436_done_r7_1_4_3_2_3, f2436_done_r7_1_4_3_2_4]
end ShanDenseSearch
