import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block59
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_0_1_1_2 : CutState := ⟨13,[9232,8712,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,529,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,4116]),(false,[292,8228]),(false,[196,324,8260]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_1_0_1_1_2 : frontier 4 4 f2436_state_r7_1_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_1_2 : cutEval 4 f2436_state_r7_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_0_1_1_2]
  rfl
def f2436_state_r7_1_0_1_1_3 : CutState := ⟨13,[9248,8712,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106]),(false,[530]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[276,8212]),(false,[164,292,4132]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_0_1_1_3 : frontier 4 4 f2436_state_r7_1_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_1_3 : cutEval 4 f2436_state_r7_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_0_1_1_3]
  rfl
def f2436_state_r7_1_0_1_1_4 : CutState := ⟨13,[8712,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_1_0_1_1_4 : frontier 4 1 f2436_state_r7_1_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_1_4 : cutEval 4 f2436_state_r7_1_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_1_1_4]
  rfl
def f2436_state_r7_1_0_1_1 : CutState := ⟨14,[8712,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_1_0_1_1 : frontier 4 1 f2436_state_r7_1_0_1_1 = [f2436_state_r7_1_0_1_1_0, f2436_state_r7_1_0_1_1_1, f2436_state_r7_1_0_1_1_2, f2436_state_r7_1_0_1_1_3, f2436_state_r7_1_0_1_1_4] := by decide +kernel
theorem f2436_done_r7_1_0_1_1 : cutEval 4 f2436_state_r7_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_1_1]
  simp [f2436_done_r7_1_0_1_1_0, f2436_done_r7_1_0_1_1_1, f2436_done_r7_1_0_1_1_2, f2436_done_r7_1_0_1_1_3, f2436_done_r7_1_0_1_1_4]
def f2436_state_r7_1_0_1_2 : CutState := ⟨14,[8720,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6152,6160,6176]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_1_0_1_2 : frontier 4 5 f2436_state_r7_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_2 : cutEval 4 f2436_state_r7_1_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_0_1_2]
  rfl
def f2436_state_r7_1_0_1_3 : CutState := ⟨14,[8736,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6145,6152,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_1_0_1_3 : frontier 4 5 f2436_state_r7_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_3 : cutEval 4 f2436_state_r7_1_0_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_0_1_3]
  rfl
def f2436_state_r7_1_0_1_4 : CutState := ⟨14,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_1_0_1_4 : frontier 4 1 f2436_state_r7_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_0_1_4 : cutEval 4 f2436_state_r7_1_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_1_4]
  rfl
def f2436_state_r7_1_0_1 : CutState := ⟨15,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_1_0_1 : frontier 4 1 f2436_state_r7_1_0_1 = [f2436_state_r7_1_0_1_0, f2436_state_r7_1_0_1_1, f2436_state_r7_1_0_1_2, f2436_state_r7_1_0_1_3, f2436_state_r7_1_0_1_4] := by decide +kernel
theorem f2436_done_r7_1_0_1 : cutEval 4 f2436_state_r7_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_0_1]
  simp [f2436_done_r7_1_0_1_0, f2436_done_r7_1_0_1_1, f2436_done_r7_1_0_1_2, f2436_done_r7_1_0_1_3, f2436_done_r7_1_0_1_4]
end ShanDenseSearch
