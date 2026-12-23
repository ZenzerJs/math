import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_1_2_2_0 : CutState := ⟨12,[10242,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034]),(false,[]),(false,[162,290,1058]),(false,[194,322]),(false,[268,1036,2060,4108]),(false,[2068]),(false,[]),(false,[2116]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r8_0_4_1_2_2_0 : frontier 4 1 f2436_state_r8_0_4_1_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_0 : cutEval 4 f2436_state_r8_0_4_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_2_0]
  rfl
def f2436_state_r8_0_4_1_2_2_1_0 : CutState := ⟨11,[145,10244,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[290,8226]),(false,[322]),(false,[268,1036,4108]),(false,[532,4116]),(false,[1060]),(false,[4164]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_4_1_2_2_1_0 : frontier 4 3 f2436_state_r8_0_4_1_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_1_0 : cutEval 4 f2436_state_r8_0_4_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_4_1_2_2_1_0]
  rfl
def f2436_state_r8_0_4_1_2_2_1_1 : CutState := ⟨11,[529,10244,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[266,1034,2058]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[4116]),(false,[1060]),(false,[4164]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r8_0_4_1_2_2_1_1 : frontier 4 2 f2436_state_r8_0_4_1_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_1_1 : cutEval 4 f2436_state_r8_0_4_1_2_2_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_4_1_2_2_1_1]
  rfl
def f2436_state_r8_0_4_1_2_2_1_2 : CutState := ⟨11,[4113,10244,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058]),(false,[2066]),(false,[8226]),(false,[2114,8258]),(false,[268,1036,4108]),(false,[532]),(false,[1060]),(false,[4164]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_4_1_2_2_1_2 : frontier 4 3 f2436_state_r8_0_4_1_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_1_2 : cutEval 4 f2436_state_r8_0_4_1_2_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_4_1_2_2_1_2]
  rfl
def f2436_state_r8_0_4_1_2_2_1_3 : CutState := ⟨11,[10244,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[532,4116]),(false,[1060]),(false,[4164]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r8_0_4_1_2_2_1_3 : frontier 4 3 f2436_state_r8_0_4_1_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_1_3 : cutEval 4 f2436_state_r8_0_4_1_2_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_4_1_2_2_1_3]
  rfl
def f2436_state_r8_0_4_1_2_2_1 : CutState := ⟨12,[10244,9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[290,8226]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[532,4116]),(false,[1060]),(false,[4164]),(false,[592]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r8_0_4_1_2_2_1 : frontier 4 1 f2436_state_r8_0_4_1_2_2_1 = [f2436_state_r8_0_4_1_2_2_1_0, f2436_state_r8_0_4_1_2_2_1_1, f2436_state_r8_0_4_1_2_2_1_2, f2436_state_r8_0_4_1_2_2_1_3] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_1 : cutEval 4 f2436_state_r8_0_4_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_2_1]
  simp [f2436_done_r8_0_4_1_2_2_1_0, f2436_done_r8_0_4_1_2_2_1_1, f2436_done_r8_0_4_1_2_2_1_2, f2436_done_r8_0_4_1_2_2_1_3]
def f2436_state_r8_0_4_1_2_2_2 : CutState := ⟨12,[9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[268,1036,2060,4108]),(false,[532,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_2_2_2 : frontier 4 1 f2436_state_r8_0_4_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2_2 : cutEval 4 f2436_state_r8_0_4_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_2_2]
  rfl
def f2436_state_r8_0_4_1_2_2 : CutState := ⟨13,[9232,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[268,1036,2060,4108]),(false,[532,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_2_2 : frontier 4 1 f2436_state_r8_0_4_1_2_2 = [f2436_state_r8_0_4_1_2_2_0, f2436_state_r8_0_4_1_2_2_1, f2436_state_r8_0_4_1_2_2_2] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_2 : cutEval 4 f2436_state_r8_0_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_2]
  simp [f2436_done_r8_0_4_1_2_2_0, f2436_done_r8_0_4_1_2_2_1, f2436_done_r8_0_4_1_2_2_2]
end ShanDenseSearch
