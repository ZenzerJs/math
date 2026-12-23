import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block73
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_1_2_1_0_5 : CutState := ⟨11,[6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_1_2_1_0_5 : frontier 4 1 f2436_state_r7_1_2_1_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_5 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1_0_5]
  rfl
def f2436_state_r7_1_2_1_2_1_0 : CutState := ⟨12,[6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_1_2_1_0 : frontier 4 1 f2436_state_r7_1_2_1_2_1_0 = [f2436_state_r7_1_2_1_2_1_0_0, f2436_state_r7_1_2_1_2_1_0_1, f2436_state_r7_1_2_1_2_1_0_2, f2436_state_r7_1_2_1_2_1_0_3, f2436_state_r7_1_2_1_2_1_0_4, f2436_state_r7_1_2_1_2_1_0_5] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0 : cutEval 4 f2436_state_r7_1_2_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1_0]
  simp [f2436_done_r7_1_2_1_2_1_0_0, f2436_done_r7_1_2_1_2_1_0_1, f2436_done_r7_1_2_1_2_1_0_2, f2436_done_r7_1_2_1_2_1_0_3, f2436_done_r7_1_2_1_2_1_0_4, f2436_done_r7_1_2_1_2_1_0_5]
def f2436_state_r7_1_2_1_2_1_1 : CutState := ⟨12,[9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_1_2_1_1 : frontier 4 1 f2436_state_r7_1_2_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_1 : cutEval 4 f2436_state_r7_1_2_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1_1]
  rfl
def f2436_state_r7_1_2_1_2_1 : CutState := ⟨13,[9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_1_2_1 : frontier 4 1 f2436_state_r7_1_2_1_2_1 = [f2436_state_r7_1_2_1_2_1_0, f2436_state_r7_1_2_1_2_1_1] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1 : cutEval 4 f2436_state_r7_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1]
  simp [f2436_done_r7_1_2_1_2_1_0, f2436_done_r7_1_2_1_2_1_1]
def f2436_state_r7_1_2_1_2_2 : CutState := ⟨13,[9220,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,4108]),(false,[148,276,4116]),(false,[]),(false,[196,324,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_1_2_2 : frontier 4 1 f2436_state_r7_1_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_2 : cutEval 4 f2436_state_r7_1_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_2]
  rfl
def f2436_state_r7_1_2_1_2_3 : CutState := ⟨13,[9248,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[276]),(false,[]),(false,[196,324,4164,8260]),(false,[208,336,1104]),(false,[])],1,11⟩
theorem f2436_children_r7_1_2_1_2_3 : frontier 4 1 f2436_state_r7_1_2_1_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_3 : cutEval 4 f2436_state_r7_1_2_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_3]
  rfl
def f2436_state_r7_1_2_1_2_4 : CutState := ⟨13,[8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r7_1_2_1_2_4 : frontier 4 1 f2436_state_r7_1_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_4 : cutEval 4 f2436_state_r7_1_2_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_4]
  rfl
def f2436_state_r7_1_2_1_2 : CutState := ⟨14,[8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6145,6152,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r7_1_2_1_2 : frontier 4 1 f2436_state_r7_1_2_1_2 = [f2436_state_r7_1_2_1_2_0, f2436_state_r7_1_2_1_2_1, f2436_state_r7_1_2_1_2_2, f2436_state_r7_1_2_1_2_3, f2436_state_r7_1_2_1_2_4] := by decide +kernel
theorem f2436_done_r7_1_2_1_2 : cutEval 4 f2436_state_r7_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2]
  simp [f2436_done_r7_1_2_1_2_0, f2436_done_r7_1_2_1_2_1, f2436_done_r7_1_2_1_2_2, f2436_done_r7_1_2_1_2_3, f2436_done_r7_1_2_1_2_4]
end ShanDenseSearch
