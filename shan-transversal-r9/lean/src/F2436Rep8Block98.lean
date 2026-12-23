import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_1_2_0 : CutState := ⟨13,[9218,8720,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[146,4114]),(false,[546]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_1_2_0 : frontier 4 4 f2436_state_r8_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_2_0 : cutEval 4 f2436_state_r8_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_1_2_0]
  rfl
def f2436_state_r8_1_0_1_2_1 : CutState := ⟨13,[9220,8720,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[578]),(false,[140,268,2060]),(false,[276,2068]),(false,[]),(false,[2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_1_2_1 : frontier 4 5 f2436_state_r8_1_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_2_1 : cutEval 4 f2436_state_r8_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_1_2_1]
  rfl
def f2436_state_r8_1_0_1_2_2 : CutState := ⟨13,[9224,8720,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[273,1041,4113]),(false,[289,1057,4129,8225]),(false,[138,522,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[578,4162]),(false,[140,268,2060]),(false,[148,276,2068]),(false,[8228]),(false,[2116]),(false,[336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_1_2_2 : frontier 4 2 f2436_state_r8_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_2_2 : cutEval 4 f2436_state_r8_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_0_1_2_2]
  rfl
def f2436_state_r8_1_0_1_2_3 : CutState := ⟨13,[8720,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068]),(false,[8228]),(false,[2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_1_2_3 : frontier 4 1 f2436_state_r8_1_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_2_3 : cutEval 4 f2436_state_r8_1_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_1_2_3]
  rfl
def f2436_state_r8_1_0_1_2 : CutState := ⟨14,[8720,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068]),(false,[8228]),(false,[2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_1_2 : frontier 4 1 f2436_state_r8_1_0_1_2 = [f2436_state_r8_1_0_1_2_0, f2436_state_r8_1_0_1_2_1, f2436_state_r8_1_0_1_2_2, f2436_state_r8_1_0_1_2_3] := by decide +kernel
theorem f2436_done_r8_1_0_1_2 : cutEval 4 f2436_state_r8_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_1_2]
  simp [f2436_done_r8_1_0_1_2_0, f2436_done_r8_1_0_1_2_1, f2436_done_r8_1_0_1_2_2, f2436_done_r8_1_0_1_2_3]
def f2436_state_r8_1_0_1_3_0 : CutState := ⟨13,[9218,8736,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,522,4106]),(false,[530]),(false,[162,4130]),(false,[578,4162]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_1_3_0 : frontier 4 4 f2436_state_r8_1_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_3_0 : cutEval 4 f2436_state_r8_1_0_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_1_3_0]
  rfl
def f2436_state_r8_1_0_1_3_1 : CutState := ⟨13,[9220,8736,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[578]),(false,[140,268,2060]),(false,[]),(false,[292,2084]),(false,[2116]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_1_3_1 : frontier 4 5 f2436_state_r8_1_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_3_1 : cutEval 4 f2436_state_r8_1_0_1_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_1_3_1]
  rfl
def f2436_state_r8_1_0_1_3_2 : CutState := ⟨13,[9224,8736,4612,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[273,1041,4113,8209]),(false,[289,1057,4129]),(false,[138,522,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,268,2060]),(false,[8212]),(false,[164,292,2084]),(false,[2116]),(false,[592,1104,8272]),(false,[352,1120])],1,11⟩
theorem f2436_children_r8_1_0_1_3_2 : frontier 4 2 f2436_state_r8_1_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_1_3_2 : cutEval 4 f2436_state_r8_1_0_1_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_0_1_3_2]
  rfl
end ShanDenseSearch
