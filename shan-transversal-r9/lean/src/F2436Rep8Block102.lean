import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block99
import F2436Rep8Block100
import F2436Rep8Block101
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_2_1 : CutState := ⟨14,[8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_0_2_1 : frontier 4 1 f2436_state_r8_1_0_2_1 = [f2436_state_r8_1_0_2_1_0, f2436_state_r8_1_0_2_1_1, f2436_state_r8_1_0_2_1_2, f2436_state_r8_1_0_2_1_3, f2436_state_r8_1_0_2_1_4, f2436_state_r8_1_0_2_1_5] := by decide +kernel
theorem f2436_done_r8_1_0_2_1 : cutEval 4 f2436_state_r8_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1]
  simp [f2436_done_r8_1_0_2_1_0, f2436_done_r8_1_0_2_1_1, f2436_done_r8_1_0_2_1_2, f2436_done_r8_1_0_2_1_3, f2436_done_r8_1_0_2_1_4, f2436_done_r8_1_0_2_1_5]
def f2436_state_r8_1_0_2_2 : CutState := ⟨14,[8720,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r8_1_0_2_2 : frontier 4 3 f2436_state_r8_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_2 : cutEval 4 f2436_state_r8_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_0_2_2]
  rfl
def f2436_state_r8_1_0_2_3 : CutState := ⟨14,[8736,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_0_2_3 : frontier 4 3 f2436_state_r8_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_3 : cutEval 4 f2436_state_r8_1_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_0_2_3]
  rfl
def f2436_state_r8_1_0_2_4 : CutState := ⟨14,[4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_0_2_4 : frontier 4 1 f2436_state_r8_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_4 : cutEval 4 f2436_state_r8_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_4]
  rfl
def f2436_state_r8_1_0_2 : CutState := ⟨15,[4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_1_0_2 : frontier 4 1 f2436_state_r8_1_0_2 = [f2436_state_r8_1_0_2_0, f2436_state_r8_1_0_2_1, f2436_state_r8_1_0_2_2, f2436_state_r8_1_0_2_3, f2436_state_r8_1_0_2_4] := by decide +kernel
theorem f2436_done_r8_1_0_2 : cutEval 4 f2436_state_r8_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2]
  simp [f2436_done_r8_1_0_2_0, f2436_done_r8_1_0_2_1, f2436_done_r8_1_0_2_2, f2436_done_r8_1_0_2_3, f2436_done_r8_1_0_2_4]
def f2436_state_r8_1_0_3_0 : CutState := ⟨14,[8706,4624,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_0_3_0 : frontier 4 1 f2436_state_r8_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_3_0 : cutEval 4 f2436_state_r8_1_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_3_0]
  rfl
def f2436_state_r8_1_0_3_1_0 : CutState := ⟨13,[9217,8708,4624,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578]),(false,[268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_3_1_0 : frontier 4 6 f2436_state_r8_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_3_1_0 : cutEval 4 f2436_state_r8_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_0_3_1_0]
  rfl
def f2436_state_r8_1_0_3_1_1 : CutState := ⟨13,[9218,8708,4624,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_3_1_1 : frontier 4 1 f2436_state_r8_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_3_1_1 : cutEval 4 f2436_state_r8_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_3_1_1]
  rfl
end ShanDenseSearch
