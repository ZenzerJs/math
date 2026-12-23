import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block28
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_4_0_2_3 : CutState := ⟨13,[9224,8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r6_0_4_0_2_3 : frontier 4 1 f2436_state_r6_0_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r6_0_4_0_2_3 : cutEval 4 f2436_state_r6_0_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_0_2_3]
  rfl
def f2436_state_r6_0_4_0_2 : CutState := ⟨14,[9224,8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r6_0_4_0_2 : frontier 4 1 f2436_state_r6_0_4_0_2 = [f2436_state_r6_0_4_0_2_0, f2436_state_r6_0_4_0_2_1, f2436_state_r6_0_4_0_2_2, f2436_state_r6_0_4_0_2_3] := by decide +kernel
theorem f2436_done_r6_0_4_0_2 : cutEval 4 f2436_state_r6_0_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_0_2]
  simp [f2436_done_r6_0_4_0_2_0, f2436_done_r6_0_4_0_2_1, f2436_done_r6_0_4_0_2_2, f2436_done_r6_0_4_0_2_3]
def f2436_state_r6_0_4_0_3 : CutState := ⟨14,[9232,8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r6_0_4_0_3 : frontier 4 3 f2436_state_r6_0_4_0_3 = [] := by decide +kernel
theorem f2436_done_r6_0_4_0_3 : cutEval 4 f2436_state_r6_0_4_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_4_0_3]
  rfl
def f2436_state_r6_0_4_0_4 : CutState := ⟨14,[9248,8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290,4130]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,292,4132]),(false,[8260]),(false,[592]),(false,[224,352,4192])],2,11⟩
theorem f2436_children_r6_0_4_0_4 : frontier 4 1 f2436_state_r6_0_4_0_4 = [] := by decide +kernel
theorem f2436_done_r6_0_4_0_4 : cutEval 4 f2436_state_r6_0_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_0_4]
  rfl
def f2436_state_r6_0_4_0_5 : CutState := ⟨14,[8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r6_0_4_0_5 : frontier 4 1 f2436_state_r6_0_4_0_5 = [] := by decide +kernel
theorem f2436_done_r6_0_4_0_5 : cutEval 4 f2436_state_r6_0_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_0_5]
  rfl
def f2436_state_r6_0_4_0 : CutState := ⟨15,[8705,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r6_0_4_0 : frontier 4 1 f2436_state_r6_0_4_0 = [f2436_state_r6_0_4_0_0, f2436_state_r6_0_4_0_1, f2436_state_r6_0_4_0_2, f2436_state_r6_0_4_0_3, f2436_state_r6_0_4_0_4, f2436_state_r6_0_4_0_5] := by decide +kernel
theorem f2436_done_r6_0_4_0 : cutEval 4 f2436_state_r6_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_0]
  simp [f2436_done_r6_0_4_0_0, f2436_done_r6_0_4_0_1, f2436_done_r6_0_4_0_2, f2436_done_r6_0_4_0_3, f2436_done_r6_0_4_0_4, f2436_done_r6_0_4_0_5]
def f2436_state_r6_0_4_1_0 : CutState := ⟨14,[9217,8706,2592,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(true,[10244,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r6_0_4_1_0 : frontier 4 6 f2436_state_r6_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_4_1_0 : cutEval 4 f2436_state_r6_0_4_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_4_1_0]
  rfl
def f2436_state_r6_0_4_1_1 : CutState := ⟨14,[9220,8706,2592,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[162,290,1058]),(false,[322]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r6_0_4_1_1 : frontier 4 1 f2436_state_r6_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_4_1_1 : cutEval 4 f2436_state_r6_0_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_1_1]
  rfl
end ShanDenseSearch
