import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_1_2_0 : CutState := ⟨14,[9217,8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_2_0 : frontier 4 1 f2436_state_r6_1_1_2_0 = [f2436_state_r6_1_1_2_0_0, f2436_state_r6_1_1_2_0_1, f2436_state_r6_1_1_2_0_2, f2436_state_r6_1_1_2_0_3, f2436_state_r6_1_1_2_0_4] := by decide +kernel
theorem f2436_done_r6_1_1_2_0 : cutEval 4 f2436_state_r6_1_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_2_0]
  simp [f2436_done_r6_1_1_2_0_0, f2436_done_r6_1_1_2_0_1, f2436_done_r6_1_1_2_0_2, f2436_done_r6_1_1_2_0_3, f2436_done_r6_1_1_2_0_4]
def f2436_state_r6_1_1_2_1 : CutState := ⟨14,[9218,8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_2_1 : frontier 4 5 f2436_state_r6_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r6_1_1_2_1 : cutEval 4 f2436_state_r6_1_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_1_2_1]
  rfl
def f2436_state_r6_1_1_2_2 : CutState := ⟨14,[9220,8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[530]),(false,[546]),(false,[578]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_2_2 : frontier 4 4 f2436_state_r6_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r6_1_1_2_2 : cutEval 4 f2436_state_r6_1_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_1_2_2]
  rfl
def f2436_state_r6_1_1_2_3 : CutState := ⟨14,[9232,8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,4116]),(false,[292,8228]),(false,[196,324,4164,8260]),(false,[592]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_1_1_2_3 : frontier 4 3 f2436_state_r6_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r6_1_1_2_3 : cutEval 4 f2436_state_r6_1_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_1_2_3]
  rfl
def f2436_state_r6_1_1_2_4 : CutState := ⟨14,[9248,8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106]),(false,[530]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[276,8212]),(false,[164,292,4132]),(false,[196,324,4164,8260]),(false,[592,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_1_2_4 : frontier 4 3 f2436_state_r6_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r6_1_1_2_4 : cutEval 4 f2436_state_r6_1_1_2_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_1_2_4]
  rfl
def f2436_state_r6_1_1_2_5 : CutState := ⟨14,[8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r6_1_1_2_5 : frontier 4 1 f2436_state_r6_1_1_2_5 = [] := by decide +kernel
theorem f2436_done_r6_1_1_2_5 : cutEval 4 f2436_state_r6_1_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_2_5]
  rfl
def f2436_state_r6_1_1_2 : CutState := ⟨15,[8712,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r6_1_1_2 : frontier 4 1 f2436_state_r6_1_1_2 = [f2436_state_r6_1_1_2_0, f2436_state_r6_1_1_2_1, f2436_state_r6_1_1_2_2, f2436_state_r6_1_1_2_3, f2436_state_r6_1_1_2_4, f2436_state_r6_1_1_2_5] := by decide +kernel
theorem f2436_done_r6_1_1_2 : cutEval 4 f2436_state_r6_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_2]
  simp [f2436_done_r6_1_1_2_0, f2436_done_r6_1_1_2_1, f2436_done_r6_1_1_2_2, f2436_done_r6_1_1_2_3, f2436_done_r6_1_1_2_4, f2436_done_r6_1_1_2_5]
def f2436_state_r6_1_1_3_0_0 : CutState := ⟨13,[6145,9217,8720,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_1_1_3_0_0 : frontier 4 4 f2436_state_r6_1_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_1_3_0_0 : cutEval 4 f2436_state_r6_1_1_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_1_3_0_0]
  rfl
end ShanDenseSearch
