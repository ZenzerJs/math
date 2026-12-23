import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block54
import F2436Rep0Block56
import F2436Rep0Block58
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_0_4_1 : CutState := ⟨14,[9220,8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,268,524,2060,4108]),(false,[]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_1_0_4_1 : frontier 4 3 f2436_state_r0_1_0_4_1 = [] := by decide +kernel
theorem f2436_done_r0_1_0_4_1 : cutEval 4 f2436_state_r0_1_0_4_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_4_1]
  rfl
def f2436_state_r0_1_0_4_2 : CutState := ⟨14,[9224,8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10244,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_1_0_4_2 : frontier 4 3 f2436_state_r0_1_0_4_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_4_2 : cutEval 4 f2436_state_r0_1_0_4_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_4_2]
  rfl
def f2436_state_r0_1_0_4_3 : CutState := ⟨14,[9232,8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10244,10248]),(false,[145,529,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[292]),(false,[196,324,2116,8260]),(false,[592]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_1_0_4_3 : frontier 4 3 f2436_state_r0_1_0_4_3 = [] := by decide +kernel
theorem f2436_done_r0_1_0_4_3 : cutEval 4 f2436_state_r0_1_0_4_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_4_3]
  rfl
def f2436_state_r0_1_0_4_4 : CutState := ⟨14,[8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_1_0_4_4 : frontier 4 1 f2436_state_r0_1_0_4_4 = [] := by decide +kernel
theorem f2436_done_r0_1_0_4_4 : cutEval 4 f2436_state_r0_1_0_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_4_4]
  rfl
def f2436_state_r0_1_0_4 : CutState := ⟨15,[8736,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_1_0_4 : frontier 4 1 f2436_state_r0_1_0_4 = [f2436_state_r0_1_0_4_0, f2436_state_r0_1_0_4_1, f2436_state_r0_1_0_4_2, f2436_state_r0_1_0_4_3, f2436_state_r0_1_0_4_4] := by decide +kernel
theorem f2436_done_r0_1_0_4 : cutEval 4 f2436_state_r0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_4]
  simp [f2436_done_r0_1_0_4_0, f2436_done_r0_1_0_4_1, f2436_done_r0_1_0_4_2, f2436_done_r0_1_0_4_3, f2436_done_r0_1_0_4_4]
def f2436_state_r0_1_0_5 : CutState := ⟨15,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r0_1_0_5 : frontier 4 1 f2436_state_r0_1_0_5 = [] := by decide +kernel
theorem f2436_done_r0_1_0_5 : cutEval 4 f2436_state_r0_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_5]
  rfl
def f2436_state_r0_1_0 : CutState := ⟨16,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r0_1_0 : frontier 4 1 f2436_state_r0_1_0 = [f2436_state_r0_1_0_0, f2436_state_r0_1_0_1, f2436_state_r0_1_0_2, f2436_state_r0_1_0_3, f2436_state_r0_1_0_4, f2436_state_r0_1_0_5] := by decide +kernel
theorem f2436_done_r0_1_0 : cutEval 4 f2436_state_r0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0]
  simp [f2436_done_r0_1_0_0, f2436_done_r0_1_0_1, f2436_done_r0_1_0_2, f2436_done_r0_1_0_3, f2436_done_r0_1_0_4, f2436_done_r0_1_0_5]
def f2436_state_r0_1_1_0 : CutState := ⟨15,[8705,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r0_1_1_0 : frontier 4 4 f2436_state_r0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_1_1_0 : cutEval 4 f2436_state_r0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_1_0]
  rfl
end ShanDenseSearch
