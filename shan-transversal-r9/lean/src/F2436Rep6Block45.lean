import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_1_4_0_2_0 : CutState := ⟨12,[10248,6160,9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r6_1_1_4_0_2_0 : frontier 4 1 f2436_state_r6_1_1_4_0_2_0 = [f2436_state_r6_1_1_4_0_2_0_0, f2436_state_r6_1_1_4_0_2_0_1, f2436_state_r6_1_1_4_0_2_0_2, f2436_state_r6_1_1_4_0_2_0_3] := by decide +kernel
theorem f2436_done_r6_1_1_4_0_2_0 : cutEval 4 f2436_state_r6_1_1_4_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0_2_0]
  simp [f2436_done_r6_1_1_4_0_2_0_0, f2436_done_r6_1_1_4_0_2_0_1, f2436_done_r6_1_1_4_0_2_0_2, f2436_done_r6_1_1_4_0_2_0_3]
def f2436_state_r6_1_1_4_0_2_1 : CutState := ⟨12,[6160,9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[592,1104,8272]),(false,[224,352,2144,4192])],1,11⟩
theorem f2436_children_r6_1_1_4_0_2_1 : frontier 4 1 f2436_state_r6_1_1_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r6_1_1_4_0_2_1 : cutEval 4 f2436_state_r6_1_1_4_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0_2_1]
  rfl
def f2436_state_r6_1_1_4_0_2 : CutState := ⟨13,[6160,9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,529]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[592,1104,8272]),(false,[224,352,2144,4192])],1,11⟩
theorem f2436_children_r6_1_1_4_0_2 : frontier 4 1 f2436_state_r6_1_1_4_0_2 = [f2436_state_r6_1_1_4_0_2_0, f2436_state_r6_1_1_4_0_2_1] := by decide +kernel
theorem f2436_done_r6_1_1_4_0_2 : cutEval 4 f2436_state_r6_1_1_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0_2]
  simp [f2436_done_r6_1_1_4_0_2_0, f2436_done_r6_1_1_4_0_2_1]
def f2436_state_r6_1_1_4_0_3 : CutState := ⟨13,[6176,9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,292]),(false,[324,8260]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r6_1_1_4_0_3 : frontier 4 1 f2436_state_r6_1_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_1_4_0_3 : cutEval 4 f2436_state_r6_1_1_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0_3]
  rfl
def f2436_state_r6_1_1_4_0_4 : CutState := ⟨13,[9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_1_1_4_0_4 : frontier 4 1 f2436_state_r6_1_1_4_0_4 = [] := by decide +kernel
theorem f2436_done_r6_1_1_4_0_4 : cutEval 4 f2436_state_r6_1_1_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0_4]
  rfl
def f2436_state_r6_1_1_4_0 : CutState := ⟨14,[9217,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10248,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292,4132]),(false,[324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_1_1_4_0 : frontier 4 1 f2436_state_r6_1_1_4_0 = [f2436_state_r6_1_1_4_0_0, f2436_state_r6_1_1_4_0_1, f2436_state_r6_1_1_4_0_2, f2436_state_r6_1_1_4_0_3, f2436_state_r6_1_1_4_0_4] := by decide +kernel
theorem f2436_done_r6_1_1_4_0 : cutEval 4 f2436_state_r6_1_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_0]
  simp [f2436_done_r6_1_1_4_0_0, f2436_done_r6_1_1_4_0_1, f2436_done_r6_1_1_4_0_2, f2436_done_r6_1_1_4_0_3, f2436_done_r6_1_1_4_0_4]
def f2436_state_r6_1_1_4_1 : CutState := ⟨14,[9218,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[530]),(false,[4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_1_1_4_1 : frontier 4 5 f2436_state_r6_1_1_4_1 = [] := by decide +kernel
theorem f2436_done_r6_1_1_4_1 : cutEval 4 f2436_state_r6_1_1_4_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_1_1_4_1]
  rfl
def f2436_state_r6_1_1_4_2 : CutState := ⟨14,[9220,8736,2564,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r6_1_1_4_2 : frontier 4 1 f2436_state_r6_1_1_4_2 = [] := by decide +kernel
theorem f2436_done_r6_1_1_4_2 : cutEval 4 f2436_state_r6_1_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_1_4_2]
  rfl
end ShanDenseSearch
