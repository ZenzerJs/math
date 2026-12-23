import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block83
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_1_0_1 : CutState := ⟨13,[9224,8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[1060,4132]),(false,[]),(false,[592]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_0_1 : frontier 4 5 f2436_state_r8_0_4_1_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_0_1 : cutEval 4 f2436_state_r8_0_4_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_1_0_1]
  rfl
def f2436_state_r8_0_4_1_0_2 : CutState := ⟨13,[9232,8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_0_2 : frontier 4 6 f2436_state_r8_0_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_0_2 : cutEval 4 f2436_state_r8_0_4_1_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_4_1_0_2]
  rfl
def f2436_state_r8_0_4_1_0_3 : CutState := ⟨13,[9248,8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[162,290]),(false,[8258]),(false,[268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,4132]),(false,[]),(false,[592]),(false,[224,352,4192])],1,11⟩
theorem f2436_children_r8_0_4_1_0_3 : frontier 4 1 f2436_state_r8_0_4_1_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_0_3 : cutEval 4 f2436_state_r8_0_4_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_0_3]
  rfl
def f2436_state_r8_0_4_1_0_4 : CutState := ⟨13,[8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_0_4 : frontier 4 1 f2436_state_r8_0_4_1_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_0_4 : cutEval 4 f2436_state_r8_0_4_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_0_4]
  rfl
def f2436_state_r8_0_4_1_0 : CutState := ⟨14,[8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_0 : frontier 4 1 f2436_state_r8_0_4_1_0 = [f2436_state_r8_0_4_1_0_0, f2436_state_r8_0_4_1_0_1, f2436_state_r8_0_4_1_0_2, f2436_state_r8_0_4_1_0_3, f2436_state_r8_0_4_1_0_4] := by decide +kernel
theorem f2436_done_r8_0_4_1_0 : cutEval 4 f2436_state_r8_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_0]
  simp [f2436_done_r8_0_4_1_0_0, f2436_done_r8_0_4_1_0_1, f2436_done_r8_0_4_1_0_2, f2436_done_r8_0_4_1_0_3, f2436_done_r8_0_4_1_0_4]
def f2436_state_r8_0_4_1_1 : CutState := ⟨14,[8708,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_1 : frontier 4 6 f2436_state_r8_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_1 : cutEval 4 f2436_state_r8_0_4_1_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_4_1_1]
  rfl
def f2436_state_r8_0_4_1_2_0 : CutState := ⟨13,[9217,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_2_0 : frontier 4 4 f2436_state_r8_0_4_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_0 : cutEval 4 f2436_state_r8_0_4_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_4_1_2_0]
  rfl
def f2436_state_r8_0_4_1_2_1 : CutState := ⟨13,[9218,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[164,1060]),(false,[]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_2_1 : frontier 4 5 f2436_state_r8_0_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_1 : cutEval 4 f2436_state_r8_0_4_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_1_2_1]
  rfl
end ShanDenseSearch
