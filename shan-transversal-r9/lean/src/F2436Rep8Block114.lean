import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block113
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_1_3_3 : CutState := ⟨14,[8736,4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_3_3 : frontier 4 5 f2436_state_r8_1_1_3_3 = [] := by decide +kernel
theorem f2436_done_r8_1_1_3_3 : cutEval 4 f2436_state_r8_1_1_3_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_1_3_3]
  rfl
def f2436_state_r8_1_1_3_4 : CutState := ⟨14,[4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10248,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_1_3_4 : frontier 4 1 f2436_state_r8_1_1_3_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_3_4 : cutEval 4 f2436_state_r8_1_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_3_4]
  rfl
def f2436_state_r8_1_1_3 : CutState := ⟨15,[4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9224,9232]),(true,[10241,10248,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_1_3 : frontier 4 1 f2436_state_r8_1_1_3 = [f2436_state_r8_1_1_3_0, f2436_state_r8_1_1_3_1, f2436_state_r8_1_1_3_2, f2436_state_r8_1_1_3_3, f2436_state_r8_1_1_3_4] := by decide +kernel
theorem f2436_done_r8_1_1_3 : cutEval 4 f2436_state_r8_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_3]
  simp [f2436_done_r8_1_1_3_0, f2436_done_r8_1_1_3_1, f2436_done_r8_1_1_3_2, f2436_done_r8_1_1_3_3, f2436_done_r8_1_1_3_4]
def f2436_state_r8_1_1_4_0 : CutState := ⟨14,[8705,4640,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_1_1_4_0 : frontier 4 4 f2436_state_r8_1_1_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_1_4_0 : cutEval 4 f2436_state_r8_1_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_1_4_0]
  rfl
def f2436_state_r8_1_1_4_1 : CutState := ⟨14,[8706,4640,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_1_1_4_1 : frontier 4 1 f2436_state_r8_1_1_4_1 = [] := by decide +kernel
theorem f2436_done_r8_1_1_4_1 : cutEval 4 f2436_state_r8_1_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_4_1]
  rfl
def f2436_state_r8_1_1_4_2 : CutState := ⟨14,[8712,4640,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_1_4_2 : frontier 4 6 f2436_state_r8_1_1_4_2 = [] := by decide +kernel
theorem f2436_done_r8_1_1_4_2 : cutEval 4 f2436_state_r8_1_1_4_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_1_4_2]
  rfl
def f2436_state_r8_1_1_4_3 : CutState := ⟨14,[8720,4640,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10248,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[8228]),(false,[196,324,4164,8260]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_1_4_3 : frontier 4 5 f2436_state_r8_1_1_4_3 = [] := by decide +kernel
theorem f2436_done_r8_1_1_4_3 : cutEval 4 f2436_state_r8_1_1_4_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_1_4_3]
  rfl
def f2436_state_r8_1_1_4_4 : CutState := ⟨14,[4640,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r8_1_1_4_4 : frontier 4 1 f2436_state_r8_1_1_4_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_4_4 : cutEval 4 f2436_state_r8_1_1_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_4_4]
  rfl
end ShanDenseSearch
