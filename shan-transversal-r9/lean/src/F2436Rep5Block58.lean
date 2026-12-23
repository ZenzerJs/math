import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block56
import F2436Rep5Block57
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_0_3_1 : CutState := ⟨14,[8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_1_0_3_1 : frontier 4 1 f2436_state_r5_1_0_3_1 = [f2436_state_r5_1_0_3_1_0, f2436_state_r5_1_0_3_1_1, f2436_state_r5_1_0_3_1_2, f2436_state_r5_1_0_3_1_3, f2436_state_r5_1_0_3_1_4] := by decide +kernel
theorem f2436_done_r5_1_0_3_1 : cutEval 4 f2436_state_r5_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1]
  simp [f2436_done_r5_1_0_3_1_0, f2436_done_r5_1_0_3_1_1, f2436_done_r5_1_0_3_1_2, f2436_done_r5_1_0_3_1_3, f2436_done_r5_1_0_3_1_4]
def f2436_state_r5_1_0_3_2 : CutState := ⟨14,[8712,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r5_1_0_3_2 : frontier 4 4 f2436_state_r5_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_2 : cutEval 4 f2436_state_r5_1_0_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_1_0_3_2]
  rfl
def f2436_state_r5_1_0_3_3 : CutState := ⟨14,[8736,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r5_1_0_3_3 : frontier 4 3 f2436_state_r5_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_3 : cutEval 4 f2436_state_r5_1_0_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_0_3_3]
  rfl
def f2436_state_r5_1_0_3_4 : CutState := ⟨14,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_1_0_3_4 : frontier 4 1 f2436_state_r5_1_0_3_4 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_4 : cutEval 4 f2436_state_r5_1_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_4]
  rfl
def f2436_state_r5_1_0_3 : CutState := ⟨15,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_1_0_3 : frontier 4 1 f2436_state_r5_1_0_3 = [f2436_state_r5_1_0_3_0, f2436_state_r5_1_0_3_1, f2436_state_r5_1_0_3_2, f2436_state_r5_1_0_3_3, f2436_state_r5_1_0_3_4] := by decide +kernel
theorem f2436_done_r5_1_0_3 : cutEval 4 f2436_state_r5_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3]
  simp [f2436_done_r5_1_0_3_0, f2436_done_r5_1_0_3_1, f2436_done_r5_1_0_3_2, f2436_done_r5_1_0_3_3, f2436_done_r5_1_0_3_4]
def f2436_state_r5_1_0_4_0 : CutState := ⟨14,[8706,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r5_1_0_4_0 : frontier 4 5 f2436_state_r5_1_0_4_0 = [] := by decide +kernel
theorem f2436_done_r5_1_0_4_0 : cutEval 4 f2436_state_r5_1_0_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_1_0_4_0]
  rfl
def f2436_state_r5_1_0_4_1_0 : CutState := ⟨13,[9218,8708,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],1,11⟩
theorem f2436_children_r5_1_0_4_1_0 : frontier 4 1 f2436_state_r5_1_0_4_1_0 = [] := by decide +kernel
theorem f2436_done_r5_1_0_4_1_0 : cutEval 4 f2436_state_r5_1_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_4_1_0]
  rfl
def f2436_state_r5_1_0_4_1_1 : CutState := ⟨13,[9224,8708,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r5_1_0_4_1_1 : frontier 4 5 f2436_state_r5_1_0_4_1_1 = [] := by decide +kernel
theorem f2436_done_r5_1_0_4_1_1 : cutEval 4 f2436_state_r5_1_0_4_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_1_0_4_1_1]
  rfl
end ShanDenseSearch
