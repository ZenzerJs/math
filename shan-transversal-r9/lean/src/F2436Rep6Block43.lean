import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block41
import F2436Rep6Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_1_3_0_3_1 : CutState := ⟨12,[6176,9217,8720,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_1_1_3_0_3_1 : frontier 4 1 f2436_state_r6_1_1_3_0_3_1 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_0_3_1 : cutEval 4 f2436_state_r6_1_1_3_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_0_3_1]
  rfl
def f2436_state_r6_1_1_3_0_3 : CutState := ⟨13,[6176,9217,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_1_1_3_0_3 : frontier 4 1 f2436_state_r6_1_1_3_0_3 = [f2436_state_r6_1_1_3_0_3_0, f2436_state_r6_1_1_3_0_3_1] := by decide +kernel
theorem f2436_done_r6_1_1_3_0_3 : cutEval 4 f2436_state_r6_1_1_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_0_3]
  simp [f2436_done_r6_1_1_3_0_3_0, f2436_done_r6_1_1_3_0_3_1]
def f2436_state_r6_1_1_3_0_4 : CutState := ⟨13,[9217,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_3_0_4 : frontier 4 1 f2436_state_r6_1_1_3_0_4 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_0_4 : cutEval 4 f2436_state_r6_1_1_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_0_4]
  rfl
def f2436_state_r6_1_1_3_0 : CutState := ⟨14,[9217,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10248,10272]),(false,[145,273,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_3_0 : frontier 4 1 f2436_state_r6_1_1_3_0 = [f2436_state_r6_1_1_3_0_0, f2436_state_r6_1_1_3_0_1, f2436_state_r6_1_1_3_0_2, f2436_state_r6_1_1_3_0_3, f2436_state_r6_1_1_3_0_4] := by decide +kernel
theorem f2436_done_r6_1_1_3_0 : cutEval 4 f2436_state_r6_1_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_0]
  simp [f2436_done_r6_1_1_3_0_0, f2436_done_r6_1_1_3_0_1, f2436_done_r6_1_1_3_0_2, f2436_done_r6_1_1_3_0_3, f2436_done_r6_1_1_3_0_4]
def f2436_state_r6_1_1_3_1 : CutState := ⟨14,[9218,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_3_1 : frontier 4 4 f2436_state_r6_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_1 : cutEval 4 f2436_state_r6_1_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_1_3_1]
  rfl
def f2436_state_r6_1_1_3_2 : CutState := ⟨14,[9220,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[]),(false,[196,324,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_3_2 : frontier 4 1 f2436_state_r6_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_2 : cutEval 4 f2436_state_r6_1_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_2]
  rfl
def f2436_state_r6_1_1_3_3 : CutState := ⟨14,[9224,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152]),(true,[10241,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[8228]),(false,[196,324,4164,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_3_3 : frontier 4 3 f2436_state_r6_1_1_3_3 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_3 : cutEval 4 f2436_state_r6_1_1_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_1_3_3]
  rfl
def f2436_state_r6_1_1_3_4 : CutState := ⟨14,[9248,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10248]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[276]),(false,[]),(false,[196,324,4164,8260]),(false,[208,336,1104]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_1_3_4 : frontier 4 1 f2436_state_r6_1_1_3_4 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_4 : cutEval 4 f2436_state_r6_1_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_3_4]
  rfl
end ShanDenseSearch
