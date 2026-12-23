import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block56
import F2436Rep0Block57
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_0_2 : CutState := ⟨15,[8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_1_0_2 : frontier 4 1 f2436_state_r0_1_0_2 = [f2436_state_r0_1_0_2_0, f2436_state_r0_1_0_2_1, f2436_state_r0_1_0_2_2, f2436_state_r0_1_0_2_3, f2436_state_r0_1_0_2_4] := by decide +kernel
theorem f2436_done_r0_1_0_2 : cutEval 4 f2436_state_r0_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2]
  simp [f2436_done_r0_1_0_2_0, f2436_done_r0_1_0_2_1, f2436_done_r0_1_0_2_2, f2436_done_r0_1_0_2_3, f2436_done_r0_1_0_2_4]
def f2436_state_r0_1_0_3_0 : CutState := ⟨14,[9218,8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10248,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[146,4114]),(false,[546]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276]),(false,[8228]),(false,[196,324,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_3_0 : frontier 4 3 f2436_state_r0_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r0_1_0_3_0 : cutEval 4 f2436_state_r0_1_0_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_3_0]
  rfl
def f2436_state_r0_1_0_3_1 : CutState := ⟨14,[9220,8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,2060,4108]),(false,[148,276,2068,4116]),(false,[]),(false,[196,324,2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_3_1 : frontier 4 3 f2436_state_r0_1_0_3_1 = [] := by decide +kernel
theorem f2436_done_r0_1_0_3_1 : cutEval 4 f2436_state_r0_1_0_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_3_1]
  rfl
def f2436_state_r0_1_0_3_2 : CutState := ⟨14,[9224,8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10244,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,336,1104]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_3_2 : frontier 4 3 f2436_state_r0_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_3_2 : cutEval 4 f2436_state_r0_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_3_2]
  rfl
def f2436_state_r0_1_0_3_3 : CutState := ⟨14,[9248,8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10244,10248]),(false,[145,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[546]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[276]),(false,[]),(false,[196,324,2116,8260]),(false,[208,336,1104]),(false,[608])],2,11⟩
theorem f2436_children_r0_1_0_3_3 : frontier 4 3 f2436_state_r0_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r0_1_0_3_3 : cutEval 4 f2436_state_r0_1_0_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_3_3]
  rfl
def f2436_state_r0_1_0_3_4 : CutState := ⟨14,[8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_1_0_3_4 : frontier 4 1 f2436_state_r0_1_0_3_4 = [] := by decide +kernel
theorem f2436_done_r0_1_0_3_4 : cutEval 4 f2436_state_r0_1_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_3_4]
  rfl
def f2436_state_r0_1_0_3 : CutState := ⟨15,[8720,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_1_0_3 : frontier 4 1 f2436_state_r0_1_0_3 = [f2436_state_r0_1_0_3_0, f2436_state_r0_1_0_3_1, f2436_state_r0_1_0_3_2, f2436_state_r0_1_0_3_3, f2436_state_r0_1_0_3_4] := by decide +kernel
theorem f2436_done_r0_1_0_3 : cutEval 4 f2436_state_r0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_3]
  simp [f2436_done_r0_1_0_3_0, f2436_done_r0_1_0_3_1, f2436_done_r0_1_0_3_2, f2436_done_r0_1_0_3_3, f2436_done_r0_1_0_3_4]
def f2436_state_r0_1_0_4_0 : CutState := ⟨14,[9218,8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,4106]),(false,[530]),(false,[162,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_1_0_4_0 : frontier 4 3 f2436_state_r0_1_0_4_0 = [] := by decide +kernel
theorem f2436_done_r0_1_0_4_0 : cutEval 4 f2436_state_r0_1_0_4_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_4_0]
  rfl
end ShanDenseSearch
