import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block33
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_0_0_2 : CutState := ⟨14,[8712,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r4_1_0_0_2 : frontier 4 4 f2436_state_r4_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_0_2 : cutEval 4 f2436_state_r4_1_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_0_0_2]
  rfl
def f2436_state_r4_1_0_0_3 : CutState := ⟨14,[8720,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r4_1_0_0_3 : frontier 4 5 f2436_state_r4_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_0_3 : cutEval 4 f2436_state_r4_1_0_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_1_0_0_3]
  rfl
def f2436_state_r4_1_0_0_4 : CutState := ⟨14,[8736,4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_0_4 : frontier 4 5 f2436_state_r4_1_0_0_4 = [] := by decide +kernel
theorem f2436_done_r4_1_0_0_4 : cutEval 4 f2436_state_r4_1_0_0_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_1_0_0_4]
  rfl
def f2436_state_r4_1_0_0_5 : CutState := ⟨14,[4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r4_1_0_0_5 : frontier 4 1 f2436_state_r4_1_0_0_5 = [] := by decide +kernel
theorem f2436_done_r4_1_0_0_5 : cutEval 4 f2436_state_r4_1_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_0_5]
  rfl
def f2436_state_r4_1_0_0 : CutState := ⟨15,[4609,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720,8736]),(true,[9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r4_1_0_0 : frontier 4 1 f2436_state_r4_1_0_0 = [f2436_state_r4_1_0_0_0, f2436_state_r4_1_0_0_1, f2436_state_r4_1_0_0_2, f2436_state_r4_1_0_0_3, f2436_state_r4_1_0_0_4, f2436_state_r4_1_0_0_5] := by decide +kernel
theorem f2436_done_r4_1_0_0 : cutEval 4 f2436_state_r4_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_0]
  simp [f2436_done_r4_1_0_0_0, f2436_done_r4_1_0_0_1, f2436_done_r4_1_0_0_2, f2436_done_r4_1_0_0_3, f2436_done_r4_1_0_0_4, f2436_done_r4_1_0_0_5]
def f2436_state_r4_1_0_1_0_0 : CutState := ⟨13,[9220,8706,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[529,1041,2065,4113]),(false,[545,1057,2081,4129]),(false,[138,1034]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,2060]),(false,[]),(false,[]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_0_1_0_0 : frontier 4 1 f2436_state_r4_1_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_0_0 : cutEval 4 f2436_state_r4_1_0_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_1_0_0]
  rfl
def f2436_state_r4_1_0_1_0_1 : CutState := ⟨13,[9224,8706,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,2060]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r4_1_0_1_0_1 : frontier 4 5 f2436_state_r4_1_0_1_0_1 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_0_1 : cutEval 4 f2436_state_r4_1_0_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_1_0_1_0_1]
  rfl
def f2436_state_r4_1_0_1_0_2 : CutState := ⟨13,[9232,8706,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,529,2065,4113]),(false,[545,1057,2081,4129]),(false,[138,1034]),(false,[146,4114]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_1_0_1_0_2 : frontier 4 2 f2436_state_r4_1_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_1_0_2 : cutEval 4 f2436_state_r4_1_0_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_1_0_1_0_2]
  rfl
end ShanDenseSearch
