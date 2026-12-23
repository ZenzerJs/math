import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block127
import F2436Rep8Block130
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_0_3 : CutState := ⟨14,[8736,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_0_3 : frontier 4 3 f2436_state_r8_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_3 : cutEval 4 f2436_state_r8_1_3_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_0_3]
  rfl
def f2436_state_r8_1_3_0_4 : CutState := ⟨14,[4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_3_0_4 : frontier 4 1 f2436_state_r8_1_3_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_4 : cutEval 4 f2436_state_r8_1_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_4]
  rfl
def f2436_state_r8_1_3_0 : CutState := ⟨15,[4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_3_0 : frontier 4 1 f2436_state_r8_1_3_0 = [f2436_state_r8_1_3_0_0, f2436_state_r8_1_3_0_1, f2436_state_r8_1_3_0_2, f2436_state_r8_1_3_0_3, f2436_state_r8_1_3_0_4] := by decide +kernel
theorem f2436_done_r8_1_3_0 : cutEval 4 f2436_state_r8_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0]
  simp [f2436_done_r8_1_3_0_0, f2436_done_r8_1_3_0_1, f2436_done_r8_1_3_0_2, f2436_done_r8_1_3_0_3, f2436_done_r8_1_3_0_4]
def f2436_state_r8_1_3_1_0 : CutState := ⟨14,[8705,4610,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_1_0 : frontier 4 1 f2436_state_r8_1_3_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_1_0 : cutEval 4 f2436_state_r8_1_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_1_0]
  rfl
def f2436_state_r8_1_3_1_1 : CutState := ⟨14,[8708,4610,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_1_1 : frontier 4 4 f2436_state_r8_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_1_1 : cutEval 4 f2436_state_r8_1_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_1_1]
  rfl
def f2436_state_r8_1_3_1_2 : CutState := ⟨14,[8712,4610,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r8_1_3_1_2 : frontier 4 6 f2436_state_r8_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_1_2 : cutEval 4 f2436_state_r8_1_3_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_3_1_2]
  rfl
def f2436_state_r8_1_3_1_3 : CutState := ⟨14,[8736,4610,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_1_3 : frontier 4 1 f2436_state_r8_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_1_3 : cutEval 4 f2436_state_r8_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_1_3]
  rfl
def f2436_state_r8_1_3_1_4 : CutState := ⟨14,[4610,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_1_3_1_4 : frontier 4 1 f2436_state_r8_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_3_1_4 : cutEval 4 f2436_state_r8_1_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_1_4]
  rfl
end ShanDenseSearch
