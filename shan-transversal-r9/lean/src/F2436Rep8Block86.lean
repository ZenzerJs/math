import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block84
import F2436Rep8Block85
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_1_2_3 : CutState := ⟨13,[9248,8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,266,1034,2058]),(false,[]),(false,[162,290]),(false,[194,322,2114,8258]),(false,[268,1036,2060,4108]),(false,[532]),(false,[164,4132]),(false,[2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r8_0_4_1_2_3 : frontier 4 1 f2436_state_r8_0_4_1_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_3 : cutEval 4 f2436_state_r8_0_4_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_3]
  rfl
def f2436_state_r8_0_4_1_2_4 : CutState := ⟨13,[8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_2_4 : frontier 4 1 f2436_state_r8_0_4_1_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_2_4 : cutEval 4 f2436_state_r8_0_4_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2_4]
  rfl
def f2436_state_r8_0_4_1_2 : CutState := ⟨14,[8712,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_2 : frontier 4 1 f2436_state_r8_0_4_1_2 = [f2436_state_r8_0_4_1_2_0, f2436_state_r8_0_4_1_2_1, f2436_state_r8_0_4_1_2_2, f2436_state_r8_0_4_1_2_3, f2436_state_r8_0_4_1_2_4] := by decide +kernel
theorem f2436_done_r8_0_4_1_2 : cutEval 4 f2436_state_r8_0_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_2]
  simp [f2436_done_r8_0_4_1_2_0, f2436_done_r8_0_4_1_2_1, f2436_done_r8_0_4_1_2_2, f2436_done_r8_0_4_1_2_3, f2436_done_r8_0_4_1_2_4]
def f2436_state_r8_0_4_1_3 : CutState := ⟨14,[8720,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_1_3 : frontier 4 5 f2436_state_r8_0_4_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_3 : cutEval 4 f2436_state_r8_0_4_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_1_3]
  rfl
def f2436_state_r8_0_4_1_4 : CutState := ⟨14,[4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_0_4_1_4 : frontier 4 1 f2436_state_r8_0_4_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_4 : cutEval 4 f2436_state_r8_0_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_4]
  rfl
def f2436_state_r8_0_4_1 : CutState := ⟨15,[4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_0_4_1 : frontier 4 1 f2436_state_r8_0_4_1 = [f2436_state_r8_0_4_1_0, f2436_state_r8_0_4_1_1, f2436_state_r8_0_4_1_2, f2436_state_r8_0_4_1_3, f2436_state_r8_0_4_1_4] := by decide +kernel
theorem f2436_done_r8_0_4_1 : cutEval 4 f2436_state_r8_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1]
  simp [f2436_done_r8_0_4_1_0, f2436_done_r8_0_4_1_1, f2436_done_r8_0_4_1_2, f2436_done_r8_0_4_1_3, f2436_done_r8_0_4_1_4]
def f2436_state_r8_0_4_2_0_0 : CutState := ⟨13,[9220,8705,4612,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,1058]),(false,[]),(false,[140,268,2060]),(false,[2068]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],1,11⟩
theorem f2436_children_r8_0_4_2_0_0 : frontier 4 1 f2436_state_r8_0_4_2_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_2_0_0 : cutEval 4 f2436_state_r8_0_4_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_2_0_0]
  rfl
def f2436_state_r8_0_4_2_0_1 : CutState := ⟨13,[9224,8705,4612,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[1058,4130]),(false,[]),(false,[140,268,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_2_0_1 : frontier 4 5 f2436_state_r8_0_4_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_2_0_1 : cutEval 4 f2436_state_r8_0_4_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_2_0_1]
  rfl
end ShanDenseSearch
