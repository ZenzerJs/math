import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_0_0 : CutState := ⟨14,[8706,2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r7_1_3_0_0 : frontier 4 1 f2436_state_r7_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_0 : cutEval 4 f2436_state_r7_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_0_0]
  rfl
def f2436_state_r7_1_3_0_1_0_0 : CutState := ⟨12,[6152,9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[208,592,2128,4176]),(false,[352,2144])],0,11⟩
theorem f2436_children_r7_1_3_0_1_0_0 : frontier 4 4 f2436_state_r7_1_3_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_0_0 : cutEval 4 f2436_state_r7_1_3_0_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_0_1_0_0]
  rfl
def f2436_state_r7_1_3_0_1_0_1 : CutState := ⟨12,[6160,9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164,292,2084]),(false,[]),(false,[208,592,1104]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r7_1_3_0_1_0_1 : frontier 4 1 f2436_state_r7_1_3_0_1_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_0_1 : cutEval 4 f2436_state_r7_1_3_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_0_1_0_1]
  rfl
def f2436_state_r7_1_3_0_1_0_2 : CutState := ⟨12,[6176,9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292]),(false,[]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_1_3_0_1_0_2 : frontier 4 5 f2436_state_r7_1_3_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_0_2 : cutEval 4 f2436_state_r7_1_3_0_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_3_0_1_0_2]
  rfl
def f2436_state_r7_1_3_0_1_0_3 : CutState := ⟨12,[9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r7_1_3_0_1_0_3 : frontier 4 1 f2436_state_r7_1_3_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_0_3 : cutEval 4 f2436_state_r7_1_3_0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_0_1_0_3]
  rfl
def f2436_state_r7_1_3_0_1_0 : CutState := ⟨13,[9217,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r7_1_3_0_1_0 : frontier 4 1 f2436_state_r7_1_3_0_1_0 = [f2436_state_r7_1_3_0_1_0_0, f2436_state_r7_1_3_0_1_0_1, f2436_state_r7_1_3_0_1_0_2, f2436_state_r7_1_3_0_1_0_3] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_0 : cutEval 4 f2436_state_r7_1_3_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_0_1_0]
  simp [f2436_done_r7_1_3_0_1_0_0, f2436_done_r7_1_3_0_1_0_1, f2436_done_r7_1_3_0_1_0_2, f2436_done_r7_1_3_0_1_0_3]
def f2436_state_r7_1_3_0_1_1 : CutState := ⟨13,[9218,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164,292]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r7_1_3_0_1_1 : frontier 4 1 f2436_state_r7_1_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_1 : cutEval 4 f2436_state_r7_1_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_0_1_1]
  rfl
def f2436_state_r7_1_3_0_1_2 : CutState := ⟨13,[9224,8708,2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_0_1_2 : frontier 4 5 f2436_state_r7_1_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_0_1_2 : cutEval 4 f2436_state_r7_1_3_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_3_0_1_2]
  rfl
end ShanDenseSearch
