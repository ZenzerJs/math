import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block82
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_4_1_0 : CutState := ⟨14,[8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r5_1_4_1_0 : frontier 4 1 f2436_state_r5_1_4_1_0 = [f2436_state_r5_1_4_1_0_0, f2436_state_r5_1_4_1_0_1, f2436_state_r5_1_4_1_0_2, f2436_state_r5_1_4_1_0_3, f2436_state_r5_1_4_1_0_4] := by decide +kernel
theorem f2436_done_r5_1_4_1_0 : cutEval 4 f2436_state_r5_1_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_0]
  simp [f2436_done_r5_1_4_1_0_0, f2436_done_r5_1_4_1_0_1, f2436_done_r5_1_4_1_0_2, f2436_done_r5_1_4_1_0_3, f2436_done_r5_1_4_1_0_4]
def f2436_state_r5_1_4_1_1 : CutState := ⟨14,[8706,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[]),(false,[4130]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r5_1_4_1_1 : frontier 4 1 f2436_state_r5_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_1 : cutEval 4 f2436_state_r5_1_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_1]
  rfl
def f2436_state_r5_1_4_1_2 : CutState := ⟨14,[8712,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r5_1_4_1_2 : frontier 4 3 f2436_state_r5_1_4_1_2 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_2 : cutEval 4 f2436_state_r5_1_4_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_1_2]
  rfl
def f2436_state_r5_1_4_1_3 : CutState := ⟨14,[8720,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[10241,10248]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r5_1_4_1_3 : frontier 4 1 f2436_state_r5_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_3 : cutEval 4 f2436_state_r5_1_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_3]
  rfl
def f2436_state_r5_1_4_1_4 : CutState := ⟨14,[2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_1_4 : frontier 4 1 f2436_state_r5_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_4 : cutEval 4 f2436_state_r5_1_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_4]
  rfl
def f2436_state_r5_1_4_1 : CutState := ⟨15,[2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_1 : frontier 4 1 f2436_state_r5_1_4_1 = [f2436_state_r5_1_4_1_0, f2436_state_r5_1_4_1_1, f2436_state_r5_1_4_1_2, f2436_state_r5_1_4_1_3, f2436_state_r5_1_4_1_4] := by decide +kernel
theorem f2436_done_r5_1_4_1 : cutEval 4 f2436_state_r5_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1]
  simp [f2436_done_r5_1_4_1_0, f2436_done_r5_1_4_1_1, f2436_done_r5_1_4_1_2, f2436_done_r5_1_4_1_3, f2436_done_r5_1_4_1_4]
def f2436_state_r5_1_4_2_0 : CutState := ⟨14,[8705,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[10244,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_1_4_2_0 : frontier 4 3 f2436_state_r5_1_4_2_0 = [] := by decide +kernel
theorem f2436_done_r5_1_4_2_0 : cutEval 4 f2436_state_r5_1_4_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_2_0]
  rfl
def f2436_state_r5_1_4_2_1 : CutState := ⟨14,[8706,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_1_4_2_1 : frontier 4 3 f2436_state_r5_1_4_2_1 = [] := by decide +kernel
theorem f2436_done_r5_1_4_2_1 : cutEval 4 f2436_state_r5_1_4_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_2_1]
  rfl
end ShanDenseSearch
