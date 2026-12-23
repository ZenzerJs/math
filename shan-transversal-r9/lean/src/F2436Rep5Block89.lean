import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block82
import F2436Rep5Block83
import F2436Rep5Block84
import F2436Rep5Block85
import F2436Rep5Block87
import F2436Rep5Block88
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_4_3_3_3 : CutState := ⟨13,[9232,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,273,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146]),(false,[546]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r5_1_4_3_3_3 : frontier 4 1 f2436_state_r5_1_4_3_3_3 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_3 : cutEval 4 f2436_state_r5_1_4_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_3]
  rfl
def f2436_state_r5_1_4_3_3_4 : CutState := ⟨13,[8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r5_1_4_3_3_4 : frontier 4 1 f2436_state_r5_1_4_3_3_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_3_4 : cutEval 4 f2436_state_r5_1_4_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3_4]
  rfl
def f2436_state_r5_1_4_3_3 : CutState := ⟨14,[8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[10241,10244]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r5_1_4_3_3 : frontier 4 1 f2436_state_r5_1_4_3_3 = [f2436_state_r5_1_4_3_3_0, f2436_state_r5_1_4_3_3_1, f2436_state_r5_1_4_3_3_2, f2436_state_r5_1_4_3_3_3, f2436_state_r5_1_4_3_3_4] := by decide +kernel
theorem f2436_done_r5_1_4_3_3 : cutEval 4 f2436_state_r5_1_4_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_3]
  simp [f2436_done_r5_1_4_3_3_0, f2436_done_r5_1_4_3_3_1, f2436_done_r5_1_4_3_3_2, f2436_done_r5_1_4_3_3_3, f2436_done_r5_1_4_3_3_4]
def f2436_state_r5_1_4_3_4 : CutState := ⟨14,[2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_3_4 : frontier 4 1 f2436_state_r5_1_4_3_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_3_4 : cutEval 4 f2436_state_r5_1_4_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3_4]
  rfl
def f2436_state_r5_1_4_3 : CutState := ⟨15,[2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r5_1_4_3 : frontier 4 1 f2436_state_r5_1_4_3 = [f2436_state_r5_1_4_3_0, f2436_state_r5_1_4_3_1, f2436_state_r5_1_4_3_2, f2436_state_r5_1_4_3_3, f2436_state_r5_1_4_3_4] := by decide +kernel
theorem f2436_done_r5_1_4_3 : cutEval 4 f2436_state_r5_1_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_3]
  simp [f2436_done_r5_1_4_3_0, f2436_done_r5_1_4_3_1, f2436_done_r5_1_4_3_2, f2436_done_r5_1_4_3_3, f2436_done_r5_1_4_3_4]
def f2436_state_r5_1_4_4 : CutState := ⟨15,[2592,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r5_1_4_4 : frontier 4 4 f2436_state_r5_1_4_4 = [] := by decide +kernel
theorem f2436_done_r5_1_4_4 : cutEval 4 f2436_state_r5_1_4_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_1_4_4]
  rfl
def f2436_state_r5_1_4_5 : CutState := ⟨15,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem f2436_children_r5_1_4_5 : frontier 4 1 f2436_state_r5_1_4_5 = [] := by decide +kernel
theorem f2436_done_r5_1_4_5 : cutEval 4 f2436_state_r5_1_4_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4_5]
  rfl
def f2436_state_r5_1_4 : CutState := ⟨16,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,11⟩
theorem f2436_children_r5_1_4 : frontier 4 1 f2436_state_r5_1_4 = [f2436_state_r5_1_4_0, f2436_state_r5_1_4_1, f2436_state_r5_1_4_2, f2436_state_r5_1_4_3, f2436_state_r5_1_4_4, f2436_state_r5_1_4_5] := by decide +kernel
theorem f2436_done_r5_1_4 : cutEval 4 f2436_state_r5_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_4]
  simp [f2436_done_r5_1_4_0, f2436_done_r5_1_4_1, f2436_done_r5_1_4_2, f2436_done_r5_1_4_3, f2436_done_r5_1_4_4, f2436_done_r5_1_4_5]
end ShanDenseSearch
