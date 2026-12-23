import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block107
import F2436Rep8Block108
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_1_0_3_0 : CutState := ⟨13,[9217,8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_1_0_3_0 : frontier 4 5 f2436_state_r8_1_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_3_0 : cutEval 4 f2436_state_r8_1_1_0_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_1_0_3_0]
  rfl
def f2436_state_r8_1_1_0_3_1 : CutState := ⟨13,[9218,8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_1_0_3_1 : frontier 4 5 f2436_state_r8_1_1_0_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_3_1 : cutEval 4 f2436_state_r8_1_1_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_1_0_3_1]
  rfl
def f2436_state_r8_1_1_0_3_2 : CutState := ⟨13,[9224,8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,4108]),(false,[8212]),(false,[292,4132]),(false,[4164]),(false,[592,1104,8272]),(false,[352,1120])],1,11⟩
theorem f2436_children_r8_1_1_0_3_2 : frontier 4 2 f2436_state_r8_1_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_3_2 : cutEval 4 f2436_state_r8_1_1_0_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_1_0_3_2]
  rfl
def f2436_state_r8_1_1_0_3_3 : CutState := ⟨13,[9232,8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,2065]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,4162]),(false,[268,1036,4108,8204]),(false,[]),(false,[292]),(false,[4164]),(false,[592]),(false,[352,1120])],1,11⟩
theorem f2436_children_r8_1_1_0_3_3 : frontier 4 1 f2436_state_r8_1_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_3_3 : cutEval 4 f2436_state_r8_1_1_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_3_3]
  rfl
def f2436_state_r8_1_1_0_3_4 : CutState := ⟨13,[8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_0_3_4 : frontier 4 1 f2436_state_r8_1_1_0_3_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_3_4 : cutEval 4 f2436_state_r8_1_1_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_3_4]
  rfl
def f2436_state_r8_1_1_0_3 : CutState := ⟨14,[8736,4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_1_0_3 : frontier 4 1 f2436_state_r8_1_1_0_3 = [f2436_state_r8_1_1_0_3_0, f2436_state_r8_1_1_0_3_1, f2436_state_r8_1_1_0_3_2, f2436_state_r8_1_1_0_3_3, f2436_state_r8_1_1_0_3_4] := by decide +kernel
theorem f2436_done_r8_1_1_0_3 : cutEval 4 f2436_state_r8_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_3]
  simp [f2436_done_r8_1_1_0_3_0, f2436_done_r8_1_1_0_3_1, f2436_done_r8_1_1_0_3_2, f2436_done_r8_1_1_0_3_3, f2436_done_r8_1_1_0_3_4]
def f2436_state_r8_1_1_0_4 : CutState := ⟨14,[4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_1_1_0_4 : frontier 4 1 f2436_state_r8_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_1_0_4 : cutEval 4 f2436_state_r8_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0_4]
  rfl
def f2436_state_r8_1_1_0 : CutState := ⟨15,[4609,2564,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_1_1_0 : frontier 4 1 f2436_state_r8_1_1_0 = [f2436_state_r8_1_1_0_0, f2436_state_r8_1_1_0_1, f2436_state_r8_1_1_0_2, f2436_state_r8_1_1_0_3, f2436_state_r8_1_1_0_4] := by decide +kernel
theorem f2436_done_r8_1_1_0 : cutEval 4 f2436_state_r8_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_1_0]
  simp [f2436_done_r8_1_1_0_0, f2436_done_r8_1_1_0_1, f2436_done_r8_1_1_0_2, f2436_done_r8_1_1_0_3, f2436_done_r8_1_1_0_4]
end ShanDenseSearch
