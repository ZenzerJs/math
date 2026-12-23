import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block111
import F2436Rep8Block112
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_1_2_3_4 : CutState := ⟨13,[9232,8736,4616,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,529,2065,4113]),(false,[289,1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[]),(false,[578,4162]),(false,[140,268,1036,8204]),(false,[]),(false,[292]),(false,[324,4164,8260]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r8_1_1_2_3_4 : frontier 4 1 f2436_state_r8_1_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_2_3_4 : cutEval 4 f2436_state_r8_1_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_2_3_4]
  rfl
def f2436_state_r8_1_1_2_3_5 : CutState := ⟨13,[8736,4616,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,8204]),(false,[8212]),(false,[164,292,4132]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_2_3_5 : frontier 4 1 f2436_state_r8_1_1_2_3_5 = [] := by decide +kernel
theorem f2436_done_r8_1_1_2_3_5 : cutEval 4 f2436_state_r8_1_1_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_2_3_5]
  rfl
def f2436_state_r8_1_1_2_3 : CutState := ⟨14,[8736,4616,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,8204]),(false,[8212]),(false,[164,292,4132]),(false,[196,324,4164,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_2_3 : frontier 4 1 f2436_state_r8_1_1_2_3 = [f2436_state_r8_1_1_2_3_0, f2436_state_r8_1_1_2_3_1, f2436_state_r8_1_1_2_3_2, f2436_state_r8_1_1_2_3_3, f2436_state_r8_1_1_2_3_4, f2436_state_r8_1_1_2_3_5] := by decide +kernel
theorem f2436_done_r8_1_1_2_3 : cutEval 4 f2436_state_r8_1_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_2_3]
  simp [f2436_done_r8_1_1_2_3_0, f2436_done_r8_1_1_2_3_1, f2436_done_r8_1_1_2_3_2, f2436_done_r8_1_1_2_3_3, f2436_done_r8_1_1_2_3_4, f2436_done_r8_1_1_2_3_5]
def f2436_state_r8_1_1_2_4 : CutState := ⟨14,[4616,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_1_2_4 : frontier 4 1 f2436_state_r8_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_2_4 : cutEval 4 f2436_state_r8_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_2_4]
  rfl
def f2436_state_r8_1_1_2 : CutState := ⟨15,[4616,2564,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_1_2 : frontier 4 1 f2436_state_r8_1_1_2 = [f2436_state_r8_1_1_2_0, f2436_state_r8_1_1_2_1, f2436_state_r8_1_1_2_2, f2436_state_r8_1_1_2_3, f2436_state_r8_1_1_2_4] := by decide +kernel
theorem f2436_done_r8_1_1_2 : cutEval 4 f2436_state_r8_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_2]
  simp [f2436_done_r8_1_1_2_0, f2436_done_r8_1_1_2_1, f2436_done_r8_1_1_2_2, f2436_done_r8_1_1_2_3, f2436_done_r8_1_1_2_4]
def f2436_state_r8_1_1_3_0 : CutState := ⟨14,[8705,4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[10248,10256,10272]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_3_0 : frontier 4 5 f2436_state_r8_1_1_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_1_3_0 : cutEval 4 f2436_state_r8_1_1_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_1_3_0]
  rfl
def f2436_state_r8_1_1_3_1 : CutState := ⟨14,[8706,4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232]),(true,[10241,10248,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[]),(false,[4130]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_3_1 : frontier 4 1 f2436_state_r8_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_1_3_1 : cutEval 4 f2436_state_r8_1_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_3_1]
  rfl
def f2436_state_r8_1_1_3_2 : CutState := ⟨14,[8712,4624,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r8_1_1_3_2 : frontier 4 6 f2436_state_r8_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_1_3_2 : cutEval 4 f2436_state_r8_1_1_3_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_1_3_2]
  rfl
end ShanDenseSearch
