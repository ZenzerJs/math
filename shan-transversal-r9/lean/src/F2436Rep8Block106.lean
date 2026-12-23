import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block105
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_4_1_2_1 : CutState := ⟨12,[10272,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113,8209]),(false,[161,289,1057]),(false,[138,522,4106]),(false,[]),(false,[1058]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068]),(false,[164,292]),(false,[2116,4164]),(false,[]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r8_1_0_4_1_2_1 : frontier 4 1 f2436_state_r8_1_0_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_1 : cutEval 4 f2436_state_r8_1_0_4_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_2_1]
  rfl
def f2436_state_r8_1_0_4_1_2_2 : CutState := ⟨12,[9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_4_1_2_2 : frontier 4 1 f2436_state_r8_1_0_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_2 : cutEval 4 f2436_state_r8_1_0_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_2_2]
  rfl
def f2436_state_r8_1_0_4_1_2 : CutState := ⟨13,[9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_4_1_2 : frontier 4 1 f2436_state_r8_1_0_4_1_2 = [f2436_state_r8_1_0_4_1_2_0, f2436_state_r8_1_0_4_1_2_1, f2436_state_r8_1_0_4_1_2_2] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2 : cutEval 4 f2436_state_r8_1_0_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_2]
  simp [f2436_done_r8_1_0_4_1_2_0, f2436_done_r8_1_0_4_1_2_1, f2436_done_r8_1_0_4_1_2_2]
def f2436_state_r8_1_0_4_1_3 : CutState := ⟨13,[9248,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[292,2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r8_1_0_4_1_3 : frontier 4 1 f2436_state_r8_1_0_4_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_3 : cutEval 4 f2436_state_r8_1_0_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_3]
  rfl
def f2436_state_r8_1_0_4_1_4 : CutState := ⟨13,[8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_1_0_4_1_4 : frontier 4 1 f2436_state_r8_1_0_4_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_4 : cutEval 4 f2436_state_r8_1_0_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_4]
  rfl
def f2436_state_r8_1_0_4_1 : CutState := ⟨14,[8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_1_0_4_1 : frontier 4 1 f2436_state_r8_1_0_4_1 = [f2436_state_r8_1_0_4_1_0, f2436_state_r8_1_0_4_1_1, f2436_state_r8_1_0_4_1_2, f2436_state_r8_1_0_4_1_3, f2436_state_r8_1_0_4_1_4] := by decide +kernel
theorem f2436_done_r8_1_0_4_1 : cutEval 4 f2436_state_r8_1_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1]
  simp [f2436_done_r8_1_0_4_1_0, f2436_done_r8_1_0_4_1_1, f2436_done_r8_1_0_4_1_2, f2436_done_r8_1_0_4_1_3, f2436_done_r8_1_0_4_1_4]
def f2436_state_r8_1_0_4_2 : CutState := ⟨14,[8712,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,4162]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_4_2 : frontier 4 5 f2436_state_r8_1_0_4_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_2 : cutEval 4 f2436_state_r8_1_0_4_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_4_2]
  rfl
def f2436_state_r8_1_0_4_3 : CutState := ⟨14,[8720,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_1_0_4_3 : frontier 4 6 f2436_state_r8_1_0_4_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_3 : cutEval 4 f2436_state_r8_1_0_4_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_0_4_3]
  rfl
end ShanDenseSearch
