import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block53
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_3_2_2_0_1 : CutState := ⟨12,[6145,9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,545,1057,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_3_2_2_0_1 : frontier 4 1 f2436_state_r6_1_3_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_2_0_1 : cutEval 4 f2436_state_r6_1_3_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_2_0_1]
  rfl
def f2436_state_r6_1_3_2_2_0 : CutState := ⟨13,[6145,9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,273,1041,8209]),(false,[161,289,545,1057,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_3_2_2_0 : frontier 4 1 f2436_state_r6_1_3_2_2_0 = [f2436_state_r6_1_3_2_2_0_0, f2436_state_r6_1_3_2_2_0_1] := by decide +kernel
theorem f2436_done_r6_1_3_2_2_0 : cutEval 4 f2436_state_r6_1_3_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_2_0]
  simp [f2436_done_r6_1_3_2_2_0_0, f2436_done_r6_1_3_2_2_0_1]
def f2436_state_r6_1_3_2_2_1 : CutState := ⟨13,[6148,9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_3_2_2_1 : frontier 4 1 f2436_state_r6_1_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_2_1 : cutEval 4 f2436_state_r6_1_3_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_2_1]
  rfl
def f2436_state_r6_1_3_2_2_2 : CutState := ⟨13,[6152,9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r6_1_3_2_2_2 : frontier 4 4 f2436_state_r6_1_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_2_2 : cutEval 4 f2436_state_r6_1_3_2_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_3_2_2_2]
  rfl
def f2436_state_r6_1_3_2_2_3 : CutState := ⟨13,[9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_3_2_2_3 : frontier 4 1 f2436_state_r6_1_3_2_2_3 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_2_3 : cutEval 4 f2436_state_r6_1_3_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_2_3]
  rfl
def f2436_state_r6_1_3_2_2 : CutState := ⟨14,[9224,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_3_2_2 : frontier 4 1 f2436_state_r6_1_3_2_2 = [f2436_state_r6_1_3_2_2_0, f2436_state_r6_1_3_2_2_1, f2436_state_r6_1_3_2_2_2, f2436_state_r6_1_3_2_2_3] := by decide +kernel
theorem f2436_done_r6_1_3_2_2 : cutEval 4 f2436_state_r6_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_2]
  simp [f2436_done_r6_1_3_2_2_0, f2436_done_r6_1_3_2_2_1, f2436_done_r6_1_3_2_2_2, f2436_done_r6_1_3_2_2_3]
def f2436_state_r6_1_3_2_3 : CutState := ⟨14,[9232,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10241,10248,10272]),(false,[145,273,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[196,324,2116,4164]),(false,[208,336,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_3_2_3 : frontier 4 1 f2436_state_r6_1_3_2_3 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_3 : cutEval 4 f2436_state_r6_1_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_3]
  rfl
def f2436_state_r6_1_3_2_4_0_0_0 : CutState := ⟨11,[145,10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[289,545]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[]),(false,[]),(false,[140,268,1036]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r6_1_3_2_4_0_0_0 : frontier 4 1 f2436_state_r6_1_3_2_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0_0 : cutEval 4 f2436_state_r6_1_3_2_4_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_0_0_0]
  rfl
end ShanDenseSearch
