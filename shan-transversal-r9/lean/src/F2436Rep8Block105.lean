import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_4_0 : CutState := ⟨14,[8706,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_1_0_4_0 : frontier 4 1 f2436_state_r8_1_0_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_0 : cutEval 4 f2436_state_r8_1_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_0]
  rfl
def f2436_state_r8_1_0_4_1_0 : CutState := ⟨13,[9217,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,4113]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[]),(false,[592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r8_1_0_4_1_0 : frontier 4 6 f2436_state_r8_1_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_0 : cutEval 4 f2436_state_r8_1_0_4_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_1_0_4_1_0]
  rfl
def f2436_state_r8_1_0_4_1_1 : CutState := ⟨13,[9218,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r8_1_0_4_1_1 : frontier 4 1 f2436_state_r8_1_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_1 : cutEval 4 f2436_state_r8_1_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_1]
  rfl
def f2436_state_r8_1_0_4_1_2_0_0 : CutState := ⟨11,[273,10256,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[4164]),(false,[592,1104]),(false,[352,8288])],0,10⟩
theorem f2436_children_r8_1_0_4_1_2_0_0 : frontier 4 4 f2436_state_r8_1_0_4_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_0_0 : cutEval 4 f2436_state_r8_1_0_4_1_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_4_1_2_0_0]
  rfl
def f2436_state_r8_1_0_4_1_2_0_1 : CutState := ⟨11,[1041,10256,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[578]),(false,[268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[2116,4164]),(false,[592]),(false,[352,8288])],0,10⟩
theorem f2436_children_r8_1_0_4_1_2_0_1 : frontier 4 3 f2436_state_r8_1_0_4_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_0_1 : cutEval 4 f2436_state_r8_1_0_4_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_0_4_1_2_0_1]
  rfl
def f2436_state_r8_1_0_4_1_2_0_2 : CutState := ⟨11,[4113,10256,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[]),(false,[292]),(false,[4164]),(false,[592,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_1_0_4_1_2_0_2 : frontier 4 2 f2436_state_r8_1_0_4_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_0_2 : cutEval 4 f2436_state_r8_1_0_4_1_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_0_4_1_2_0_2]
  rfl
def f2436_state_r8_1_0_4_1_2_0_3 : CutState := ⟨11,[10256,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_1_0_4_1_2_0_3 : frontier 4 4 f2436_state_r8_1_0_4_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_0_3 : cutEval 4 f2436_state_r8_1_0_4_1_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_4_1_2_0_3]
  rfl
def f2436_state_r8_1_0_4_1_2_0 : CutState := ⟨12,[10256,9224,8708,4640,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_1_0_4_1_2_0 : frontier 4 1 f2436_state_r8_1_0_4_1_2_0 = [f2436_state_r8_1_0_4_1_2_0_0, f2436_state_r8_1_0_4_1_2_0_1, f2436_state_r8_1_0_4_1_2_0_2, f2436_state_r8_1_0_4_1_2_0_3] := by decide +kernel
theorem f2436_done_r8_1_0_4_1_2_0 : cutEval 4 f2436_state_r8_1_0_4_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_4_1_2_0]
  simp [f2436_done_r8_1_0_4_1_2_0_0, f2436_done_r8_1_0_4_1_2_0_1, f2436_done_r8_1_0_4_1_2_0_2, f2436_done_r8_1_0_4_1_2_0_3]
end ShanDenseSearch
