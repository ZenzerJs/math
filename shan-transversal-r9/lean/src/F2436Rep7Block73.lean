import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block72
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_1_2_0_3 : CutState := ⟨12,[6176,9217,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r7_1_2_1_2_0_3 : frontier 4 1 f2436_state_r7_1_2_1_2_0_3 = [f2436_state_r7_1_2_1_2_0_3_0, f2436_state_r7_1_2_1_2_0_3_1, f2436_state_r7_1_2_1_2_0_3_2, f2436_state_r7_1_2_1_2_0_3_3, f2436_state_r7_1_2_1_2_0_3_4] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_0_3 : cutEval 4 f2436_state_r7_1_2_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_0_3]
  simp [f2436_done_r7_1_2_1_2_0_3_0, f2436_done_r7_1_2_1_2_0_3_1, f2436_done_r7_1_2_1_2_0_3_2, f2436_done_r7_1_2_1_2_0_3_3, f2436_done_r7_1_2_1_2_0_3_4]
def f2436_state_r7_1_2_1_2_0_4 : CutState := ⟨12,[9217,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_1_2_0_4 : frontier 4 1 f2436_state_r7_1_2_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_0_4 : cutEval 4 f2436_state_r7_1_2_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_0_4]
  rfl
def f2436_state_r7_1_2_1_2_0 : CutState := ⟨13,[9217,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(false,[145,273,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_1_2_0 : frontier 4 1 f2436_state_r7_1_2_1_2_0 = [f2436_state_r7_1_2_1_2_0_0, f2436_state_r7_1_2_1_2_0_1, f2436_state_r7_1_2_1_2_0_2, f2436_state_r7_1_2_1_2_0_3, f2436_state_r7_1_2_1_2_0_4] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_0 : cutEval 4 f2436_state_r7_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_0]
  simp [f2436_done_r7_1_2_1_2_0_0, f2436_done_r7_1_2_1_2_0_1, f2436_done_r7_1_2_1_2_0_2, f2436_done_r7_1_2_1_2_0_3, f2436_done_r7_1_2_1_2_0_4]
def f2436_state_r7_1_2_1_2_1_0_0 : CutState := ⟨11,[145,6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,1057,2081,4129,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[276]),(false,[8228]),(false,[196,8260]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_2_1_0_0 : frontier 4 4 f2436_state_r7_1_2_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_0 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_1_2_1_0_0]
  rfl
def f2436_state_r7_1_2_1_2_1_0_1 : CutState := ⟨11,[273,6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,2081,4129,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036]),(false,[148]),(false,[8228]),(false,[324,8260]),(false,[208,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_2_1_0_1 : frontier 4 3 f2436_state_r7_1_2_1_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_1 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_1_2_1_0_1]
  rfl
def f2436_state_r7_1_2_1_2_1_0_2 : CutState := ⟨11,[1041,6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081,4129,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,336,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_2_1_0_2 : frontier 4 1 f2436_state_r7_1_2_1_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_2 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1_0_2]
  rfl
def f2436_state_r7_1_2_1_2_1_0_3 : CutState := ⟨11,[2065,6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,8225]),(false,[138,522]),(false,[4114]),(false,[546]),(false,[578,4162]),(false,[140,1036]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_2_1_0_3 : frontier 4 3 f2436_state_r7_1_2_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_3 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_1_2_1_0_3]
  rfl
def f2436_state_r7_1_2_1_2_1_0_4 : CutState := ⟨11,[4113,6152,9218,8720,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,8225]),(false,[138,522]),(false,[]),(false,[]),(false,[4162]),(false,[140,1036]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336]),(false,[])],0,10⟩
theorem f2436_children_r7_1_2_1_2_1_0_4 : frontier 4 1 f2436_state_r7_1_2_1_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_1_2_1_0_4 : cutEval 4 f2436_state_r7_1_2_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_1_2_1_0_4]
  rfl
end ShanDenseSearch
