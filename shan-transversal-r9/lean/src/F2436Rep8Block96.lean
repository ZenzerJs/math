import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block95
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_0_1_3 : CutState := ⟨13,[9232,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146]),(false,[162,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_0_1_3 : frontier 4 1 f2436_state_r8_1_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_3 : cutEval 4 f2436_state_r8_1_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_3]
  rfl
def f2436_state_r8_1_0_0_1_4 : CutState := ⟨13,[9248,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_0_0_1_4 : frontier 4 1 f2436_state_r8_1_0_0_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_4 : cutEval 4 f2436_state_r8_1_0_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_4]
  rfl
def f2436_state_r8_1_0_0_1_5 : CutState := ⟨13,[8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_0_1_5 : frontier 4 1 f2436_state_r8_1_0_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_5 : cutEval 4 f2436_state_r8_1_0_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_5]
  rfl
def f2436_state_r8_1_0_0_1 : CutState := ⟨14,[8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_0_1 : frontier 4 1 f2436_state_r8_1_0_0_1 = [f2436_state_r8_1_0_0_1_0, f2436_state_r8_1_0_0_1_1, f2436_state_r8_1_0_0_1_2, f2436_state_r8_1_0_0_1_3, f2436_state_r8_1_0_0_1_4, f2436_state_r8_1_0_0_1_5] := by decide +kernel
theorem f2436_done_r8_1_0_0_1 : cutEval 4 f2436_state_r8_1_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1]
  simp [f2436_done_r8_1_0_0_1_0, f2436_done_r8_1_0_0_1_1, f2436_done_r8_1_0_0_1_2, f2436_done_r8_1_0_0_1_3, f2436_done_r8_1_0_0_1_4, f2436_done_r8_1_0_0_1_5]
def f2436_state_r8_1_0_0_2 : CutState := ⟨14,[8720,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[]),(false,[2116,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_0_2 : frontier 4 1 f2436_state_r8_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_2 : cutEval 4 f2436_state_r8_1_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_2]
  rfl
def f2436_state_r8_1_0_0_3 : CutState := ⟨14,[8736,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[162,1058]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_0_0_3 : frontier 4 1 f2436_state_r8_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_3 : cutEval 4 f2436_state_r8_1_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_3]
  rfl
def f2436_state_r8_1_0_0_4 : CutState := ⟨14,[4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_1_0_0_4 : frontier 4 1 f2436_state_r8_1_0_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_4 : cutEval 4 f2436_state_r8_1_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_4]
  rfl
def f2436_state_r8_1_0_0 : CutState := ⟨15,[4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_1_0_0 : frontier 4 1 f2436_state_r8_1_0_0 = [f2436_state_r8_1_0_0_0, f2436_state_r8_1_0_0_1, f2436_state_r8_1_0_0_2, f2436_state_r8_1_0_0_3, f2436_state_r8_1_0_0_4] := by decide +kernel
theorem f2436_done_r8_1_0_0 : cutEval 4 f2436_state_r8_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0]
  simp [f2436_done_r8_1_0_0_0, f2436_done_r8_1_0_0_1, f2436_done_r8_1_0_0_2, f2436_done_r8_1_0_0_3, f2436_done_r8_1_0_0_4]
end ShanDenseSearch
