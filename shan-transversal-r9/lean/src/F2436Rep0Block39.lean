import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_3_0_2_1_0 : CutState := ⟨11,[145,10244,6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196]),(false,[592]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r0_0_3_3_0_2_1_0 : frontier 4 4 f2436_state_r0_0_3_3_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_1_0 : cutEval 4 f2436_state_r0_0_3_3_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_3_0_2_1_0]
  rfl
def f2436_state_r0_0_3_3_0_2_1_1 : CutState := ⟨11,[529,10244,6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[148,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r0_0_3_3_0_2_1_1 : frontier 4 1 f2436_state_r0_0_3_3_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_1_1 : cutEval 4 f2436_state_r0_0_3_3_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0_2_1_1]
  rfl
def f2436_state_r0_0_3_3_0_2_1_2 : CutState := ⟨11,[4113,10244,6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266,2058,4106]),(false,[2066]),(false,[8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,532]),(false,[164,1060]),(false,[196]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_3_3_0_2_1_2 : frontier 4 4 f2436_state_r0_0_3_3_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_1_2 : cutEval 4 f2436_state_r0_0_3_3_0_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_3_0_2_1_2]
  rfl
def f2436_state_r0_0_3_3_0_2_1_3 : CutState := ⟨11,[10244,6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[148,532,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_3_3_0_2_1_3 : frontier 4 3 f2436_state_r0_0_3_3_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_1_3 : cutEval 4 f2436_state_r0_0_3_3_0_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_3_3_0_2_1_3]
  rfl
def f2436_state_r0_0_3_3_0_2_1 : CutState := ⟨12,[10244,6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[148,532,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_3_3_0_2_1 : frontier 4 1 f2436_state_r0_0_3_3_0_2_1 = [f2436_state_r0_0_3_3_0_2_1_0, f2436_state_r0_0_3_3_0_2_1_1, f2436_state_r0_0_3_3_0_2_1_2, f2436_state_r0_0_3_3_0_2_1_3] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_1 : cutEval 4 f2436_state_r0_0_3_3_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0_2_1]
  simp [f2436_done_r0_0_3_3_0_2_1_0, f2436_done_r0_0_3_3_0_2_1_1, f2436_done_r0_0_3_3_0_2_1_2, f2436_done_r0_0_3_3_0_2_1_3]
def f2436_state_r0_0_3_3_0_2_2 : CutState := ⟨12,[6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r0_0_3_3_0_2_2 : frontier 4 1 f2436_state_r0_0_3_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2_2 : cutEval 4 f2436_state_r0_0_3_3_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0_2_2]
  rfl
def f2436_state_r0_0_3_3_0_2 : CutState := ⟨13,[6176,9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r0_0_3_3_0_2 : frontier 4 1 f2436_state_r0_0_3_3_0_2 = [f2436_state_r0_0_3_3_0_2_0, f2436_state_r0_0_3_3_0_2_1, f2436_state_r0_0_3_3_0_2_2] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_2 : cutEval 4 f2436_state_r0_0_3_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0_2]
  simp [f2436_done_r0_0_3_3_0_2_0, f2436_done_r0_0_3_3_0_2_1, f2436_done_r0_0_3_3_0_2_2]
def f2436_state_r0_0_3_3_0_3 : CutState := ⟨13,[9217,8712,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r0_0_3_3_0_3 : frontier 4 1 f2436_state_r0_0_3_3_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_3_0_3 : cutEval 4 f2436_state_r0_0_3_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_3_0_3]
  rfl
end ShanDenseSearch
