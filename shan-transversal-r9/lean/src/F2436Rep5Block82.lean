import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block81
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_4_0_3 : CutState := ⟨14,[8720,2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[10244,10248]),(false,[145,273,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r5_1_4_0_3 : frontier 4 3 f2436_state_r5_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r5_1_4_0_3 : cutEval 4 f2436_state_r5_1_4_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_4_0_3]
  rfl
def f2436_state_r5_1_4_0_4 : CutState := ⟨14,[2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_0_4 : frontier 4 1 f2436_state_r5_1_4_0_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_0_4 : cutEval 4 f2436_state_r5_1_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_0_4]
  rfl
def f2436_state_r5_1_4_0 : CutState := ⟨15,[2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_0 : frontier 4 1 f2436_state_r5_1_4_0 = [f2436_state_r5_1_4_0_0, f2436_state_r5_1_4_0_1, f2436_state_r5_1_4_0_2, f2436_state_r5_1_4_0_3, f2436_state_r5_1_4_0_4] := by decide +kernel
theorem f2436_done_r5_1_4_0 : cutEval 4 f2436_state_r5_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_0]
  simp [f2436_done_r5_1_4_0_0, f2436_done_r5_1_4_0_1, f2436_done_r5_1_4_0_2, f2436_done_r5_1_4_0_3, f2436_done_r5_1_4_0_4]
def f2436_state_r5_1_4_1_0_0 : CutState := ⟨13,[9218,8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r5_1_4_1_0_0 : frontier 4 5 f2436_state_r5_1_4_1_0_0 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_0_0 : cutEval 4 f2436_state_r5_1_4_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_1_4_1_0_0]
  rfl
def f2436_state_r5_1_4_1_0_1 : CutState := ⟨13,[9220,8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,4108]),(false,[148,276]),(false,[164,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r5_1_4_1_0_1 : frontier 4 1 f2436_state_r5_1_4_1_0_1 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_0_1 : cutEval 4 f2436_state_r5_1_4_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_0_1]
  rfl
def f2436_state_r5_1_4_1_0_2 : CutState := ⟨13,[9224,8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,4106]),(false,[]),(false,[546,4130]),(false,[578]),(false,[140,268,4108]),(false,[148,276,8212]),(false,[164,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r5_1_4_1_0_2 : frontier 4 2 f2436_state_r5_1_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_0_2 : cutEval 4 f2436_state_r5_1_4_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_1_4_1_0_2]
  rfl
def f2436_state_r5_1_4_1_0_3 : CutState := ⟨13,[9232,8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[]),(false,[8260]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r5_1_4_1_0_3 : frontier 4 1 f2436_state_r5_1_4_1_0_3 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_0_3 : cutEval 4 f2436_state_r5_1_4_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_0_3]
  rfl
def f2436_state_r5_1_4_1_0_4 : CutState := ⟨13,[8705,2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r5_1_4_1_0_4 : frontier 4 1 f2436_state_r5_1_4_1_0_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_1_0_4 : cutEval 4 f2436_state_r5_1_4_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_1_0_4]
  rfl
end ShanDenseSearch
