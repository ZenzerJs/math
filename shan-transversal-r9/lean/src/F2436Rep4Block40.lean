import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_0_3_0 : CutState := ⟨14,[8706,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9224,9248]),(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_0_3_0 : frontier 4 3 f2436_state_r4_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_0 : cutEval 4 f2436_state_r4_1_0_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_0_3_0]
  rfl
def f2436_state_r4_1_0_3_1_0 : CutState := ⟨13,[9218,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_0_3_1_0 : frontier 4 1 f2436_state_r4_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_1_0 : cutEval 4 f2436_state_r4_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_3_1_0]
  rfl
def f2436_state_r4_1_0_3_1_1 : CutState := ⟨13,[9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r4_1_0_3_1_1 : frontier 4 6 f2436_state_r4_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_1_1 : cutEval 4 f2436_state_r4_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_1_0_3_1_1]
  rfl
def f2436_state_r4_1_0_3_1_2 : CutState := ⟨13,[9248,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,529,1041,2065,4113]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r4_1_0_3_1_2 : frontier 4 1 f2436_state_r4_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_1_2 : cutEval 4 f2436_state_r4_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_3_1_2]
  rfl
def f2436_state_r4_1_0_3_1_3 : CutState := ⟨13,[8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_0_3_1_3 : frontier 4 1 f2436_state_r4_1_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_1_3 : cutEval 4 f2436_state_r4_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_3_1_3]
  rfl
def f2436_state_r4_1_0_3_1 : CutState := ⟨14,[8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_0_3_1 : frontier 4 1 f2436_state_r4_1_0_3_1 = [f2436_state_r4_1_0_3_1_0, f2436_state_r4_1_0_3_1_1, f2436_state_r4_1_0_3_1_2, f2436_state_r4_1_0_3_1_3] := by decide +kernel
theorem f2436_done_r4_1_0_3_1 : cutEval 4 f2436_state_r4_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_3_1]
  simp [f2436_done_r4_1_0_3_1_0, f2436_done_r4_1_0_3_1_1, f2436_done_r4_1_0_3_1_2, f2436_done_r4_1_0_3_1_3]
def f2436_state_r4_1_0_3_2 : CutState := ⟨14,[8712,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9248]),(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_1_0_3_2 : frontier 4 3 f2436_state_r4_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_2 : cutEval 4 f2436_state_r4_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_0_3_2]
  rfl
def f2436_state_r4_1_0_3_3 : CutState := ⟨14,[8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[6145,6148,6152,6160]),(false,[145,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_1_0_3_3 : frontier 4 6 f2436_state_r4_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_3_3 : cutEval 4 f2436_state_r4_1_0_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_1_0_3_3]
  rfl
end ShanDenseSearch
