import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block100
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_4_0_2_2 : CutState := ⟨12,[6152,9224,8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,524]),(false,[2068,4116]),(false,[164,292,8228]),(false,[8260]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r7_1_3_4_0_2_2 : frontier 4 4 f2436_state_r7_1_3_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_0_2_2 : cutEval 4 f2436_state_r7_1_3_4_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_4_0_2_2]
  rfl
def f2436_state_r7_1_3_4_0_2_3 : CutState := ⟨12,[9224,8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_0_2_3 : frontier 4 1 f2436_state_r7_1_3_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_0_2_3 : cutEval 4 f2436_state_r7_1_3_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_0_2_3]
  rfl
def f2436_state_r7_1_3_4_0_2 : CutState := ⟨13,[9224,8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(false,[145,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_0_2 : frontier 4 1 f2436_state_r7_1_3_4_0_2 = [f2436_state_r7_1_3_4_0_2_0, f2436_state_r7_1_3_4_0_2_1, f2436_state_r7_1_3_4_0_2_2, f2436_state_r7_1_3_4_0_2_3] := by decide +kernel
theorem f2436_done_r7_1_3_4_0_2 : cutEval 4 f2436_state_r7_1_3_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_0_2]
  simp [f2436_done_r7_1_3_4_0_2_0, f2436_done_r7_1_3_4_0_2_1, f2436_done_r7_1_3_4_0_2_2, f2436_done_r7_1_3_4_0_2_3]
def f2436_state_r7_1_3_4_0_3 : CutState := ⟨13,[9248,8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,1041,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[162]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292]),(false,[8260]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r7_1_3_4_0_3 : frontier 4 2 f2436_state_r7_1_3_4_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_0_3 : cutEval 4 f2436_state_r7_1_3_4_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_1_3_4_0_3]
  rfl
def f2436_state_r7_1_3_4_0_4 : CutState := ⟨13,[8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(false,[145,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_3_4_0_4 : frontier 4 1 f2436_state_r7_1_3_4_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_0_4 : cutEval 4 f2436_state_r7_1_3_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_0_4]
  rfl
def f2436_state_r7_1_3_4_0 : CutState := ⟨14,[8705,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6148,6152,6160]),(false,[145,1041,2065,4113]),(false,[161,289,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_3_4_0 : frontier 4 1 f2436_state_r7_1_3_4_0 = [f2436_state_r7_1_3_4_0_0, f2436_state_r7_1_3_4_0_1, f2436_state_r7_1_3_4_0_2, f2436_state_r7_1_3_4_0_3, f2436_state_r7_1_3_4_0_4] := by decide +kernel
theorem f2436_done_r7_1_3_4_0 : cutEval 4 f2436_state_r7_1_3_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_0]
  simp [f2436_done_r7_1_3_4_0_0, f2436_done_r7_1_3_4_0_1, f2436_done_r7_1_3_4_0_2, f2436_done_r7_1_3_4_0_3, f2436_done_r7_1_3_4_0_4]
def f2436_state_r7_1_3_4_1_0 : CutState := ⟨13,[9217,8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(false,[145,529,2065,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_1_0 : frontier 4 5 f2436_state_r7_1_3_4_1_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_1_0 : cutEval 4 f2436_state_r7_1_3_4_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_3_4_1_0]
  rfl
def f2436_state_r7_1_3_4_1_1 : CutState := ⟨13,[9220,8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,524,2060,4108]),(false,[]),(false,[]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_1_1 : frontier 4 1 f2436_state_r7_1_3_4_1_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_1_1 : cutEval 4 f2436_state_r7_1_3_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_1_1]
  rfl
end ShanDenseSearch
