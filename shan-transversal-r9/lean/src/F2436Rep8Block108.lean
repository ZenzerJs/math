import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block107
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_1_0_2_1_1 : CutState := ⟨12,[10248,9218,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[8228]),(false,[]),(false,[336,2128]),(false,[8288])],0,11⟩
theorem f2436_children_r8_1_1_0_2_1_1 : frontier 4 4 f2436_state_r8_1_1_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_1_1 : cutEval 4 f2436_state_r8_1_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_1_0_2_1_1]
  rfl
def f2436_state_r8_1_1_0_2_1_2 : CutState := ⟨12,[10272,9218,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[276]),(false,[]),(false,[]),(false,[336,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_1_1_0_2_1_2 : frontier 4 1 f2436_state_r8_1_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_1_2 : cutEval 4 f2436_state_r8_1_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2_1_2]
  rfl
def f2436_state_r8_1_1_0_2_1_3 : CutState := ⟨12,[9218,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_1_0_2_1_3 : frontier 4 1 f2436_state_r8_1_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_1_3 : cutEval 4 f2436_state_r8_1_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2_1_3]
  rfl
def f2436_state_r8_1_1_0_2_1 : CutState := ⟨13,[9218,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_1_0_2_1 : frontier 4 1 f2436_state_r8_1_1_0_2_1 = [f2436_state_r8_1_1_0_2_1_0, f2436_state_r8_1_1_0_2_1_1, f2436_state_r8_1_1_0_2_1_2, f2436_state_r8_1_1_0_2_1_3] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_1 : cutEval 4 f2436_state_r8_1_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2_1]
  simp [f2436_done_r8_1_1_0_2_1_0, f2436_done_r8_1_1_0_2_1_1, f2436_done_r8_1_1_0_2_1_2, f2436_done_r8_1_1_0_2_1_3]
def f2436_state_r8_1_1_0_2_2 : CutState := ⟨13,[9224,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,4108]),(false,[276,4116]),(false,[8228]),(false,[4164]),(false,[336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_1_0_2_2 : frontier 4 2 f2436_state_r8_1_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_2 : cutEval 4 f2436_state_r8_1_1_0_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_1_0_2_2]
  rfl
def f2436_state_r8_1_1_0_2_3 : CutState := ⟨13,[9248,8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,4162]),(false,[268,1036,4108,8204]),(false,[276]),(false,[]),(false,[4164]),(false,[336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_1_0_2_3 : frontier 4 1 f2436_state_r8_1_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_3 : cutEval 4 f2436_state_r8_1_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2_3]
  rfl
def f2436_state_r8_1_1_0_2_4 : CutState := ⟨13,[8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_1_0_2_4 : frontier 4 1 f2436_state_r8_1_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_2_4 : cutEval 4 f2436_state_r8_1_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2_4]
  rfl
def f2436_state_r8_1_1_0_2 : CutState := ⟨14,[8720,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10248,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_1_0_2 : frontier 4 1 f2436_state_r8_1_1_0_2 = [f2436_state_r8_1_1_0_2_0, f2436_state_r8_1_1_0_2_1, f2436_state_r8_1_1_0_2_2, f2436_state_r8_1_1_0_2_3, f2436_state_r8_1_1_0_2_4] := by decide +kernel
theorem f2436_done_r8_1_1_0_2 : cutEval 4 f2436_state_r8_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_2]
  simp [f2436_done_r8_1_1_0_2_0, f2436_done_r8_1_1_0_2_1, f2436_done_r8_1_1_0_2_2, f2436_done_r8_1_1_0_2_3, f2436_done_r8_1_1_0_2_4]
end ShanDenseSearch
