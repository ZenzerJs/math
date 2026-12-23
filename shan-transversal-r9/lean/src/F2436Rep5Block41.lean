import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_3_4_3_0_0_1 : CutState := ⟨11,[529,10242,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,4106]),(false,[4114]),(false,[162,290,1058]),(false,[194,322]),(false,[268,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[324,8260]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r5_0_3_4_3_0_0_1 : frontier 4 3 f2436_state_r5_0_3_4_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_0_1 : cutEval 4 f2436_state_r5_0_3_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_0_1]
  rfl
def f2436_state_r5_0_3_4_3_0_0_2 : CutState := ⟨11,[4113,10242,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,1034,4106]),(false,[530]),(false,[162,1058]),(false,[194]),(false,[140,268,2060,4108]),(false,[2068]),(false,[8228]),(false,[8260]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r5_0_3_4_3_0_0_2 : frontier 4 3 f2436_state_r5_0_3_4_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_0_2 : cutEval 4 f2436_state_r5_0_3_4_3_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_0_2]
  rfl
def f2436_state_r5_0_3_4_3_0_0_3 : CutState := ⟨11,[10242,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,4106]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[324,8260]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r5_0_3_4_3_0_0_3 : frontier 4 3 f2436_state_r5_0_3_4_3_0_0_3 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_0_3 : cutEval 4 f2436_state_r5_0_3_4_3_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_0_3]
  rfl
def f2436_state_r5_0_3_4_3_0_0 : CutState := ⟨12,[10242,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[324,8260]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r5_0_3_4_3_0_0 : frontier 4 1 f2436_state_r5_0_3_4_3_0_0 = [f2436_state_r5_0_3_4_3_0_0_0, f2436_state_r5_0_3_4_3_0_0_1, f2436_state_r5_0_3_4_3_0_0_2, f2436_state_r5_0_3_4_3_0_0_3] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_0 : cutEval 4 f2436_state_r5_0_3_4_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_3_0_0]
  simp [f2436_done_r5_0_3_4_3_0_0_0, f2436_done_r5_0_3_4_3_0_0_1, f2436_done_r5_0_3_4_3_0_0_2, f2436_done_r5_0_3_4_3_0_0_3]
def f2436_state_r5_0_3_4_3_0_1_0 : CutState := ⟨11,[145,10244,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[4129]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322]),(false,[140,268,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r5_0_3_4_3_0_1_0 : frontier 4 3 f2436_state_r5_0_3_4_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_1_0 : cutEval 4 f2436_state_r5_0_3_4_3_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_1_0]
  rfl
def f2436_state_r5_0_3_4_3_0_1_1 : CutState := ⟨11,[529,10244,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[4116]),(false,[164,292,1060]),(false,[196,324]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r5_0_3_4_3_0_1_1 : frontier 4 3 f2436_state_r5_0_3_4_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_1_1 : cutEval 4 f2436_state_r5_0_3_4_3_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_1_1]
  rfl
def f2436_state_r5_0_3_4_3_0_1_2 : CutState := ⟨11,[4113,10244,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,2058,4106]),(false,[2066]),(false,[8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[532]),(false,[164,1060]),(false,[196]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r5_0_3_4_3_0_1_2 : frontier 4 3 f2436_state_r5_0_3_4_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_1_2 : cutEval 4 f2436_state_r5_0_3_4_3_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_1_2]
  rfl
def f2436_state_r5_0_3_4_3_0_1_3 : CutState := ⟨11,[10244,9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[322,8258]),(false,[140,268,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r5_0_3_4_3_0_1_3 : frontier 4 3 f2436_state_r5_0_3_4_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_3_0_1_3 : cutEval 4 f2436_state_r5_0_3_4_3_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_3_4_3_0_1_3]
  rfl
end ShanDenseSearch
