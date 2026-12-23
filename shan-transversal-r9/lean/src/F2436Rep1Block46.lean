import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block41
import F2436Rep1Block43
import F2436Rep1Block44
import F2436Rep1Block45
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_2_3_4 : CutState := ⟨14,[8736,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_1_2_3_4 : frontier 4 3 f2436_state_r1_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_4 : cutEval 4 f2436_state_r1_1_2_3_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_2_3_4]
  rfl
def f2436_state_r1_1_2_3_5 : CutState := ⟨14,[4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120])],3,11⟩
theorem f2436_children_r1_1_2_3_5 : frontier 4 1 f2436_state_r1_1_2_3_5 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_5 : cutEval 4 f2436_state_r1_1_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3_5]
  rfl
def f2436_state_r1_1_2_3 : CutState := ⟨15,[4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224,1120])],3,11⟩
theorem f2436_children_r1_1_2_3 : frontier 4 1 f2436_state_r1_1_2_3 = [f2436_state_r1_1_2_3_0, f2436_state_r1_1_2_3_1, f2436_state_r1_1_2_3_2, f2436_state_r1_1_2_3_3, f2436_state_r1_1_2_3_4, f2436_state_r1_1_2_3_5] := by decide +kernel
theorem f2436_done_r1_1_2_3 : cutEval 4 f2436_state_r1_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3]
  simp [f2436_done_r1_1_2_3_0, f2436_done_r1_1_2_3_1, f2436_done_r1_1_2_3_2, f2436_done_r1_1_2_3_3, f2436_done_r1_1_2_3_4, f2436_done_r1_1_2_3_5]
def f2436_state_r1_1_2_4 : CutState := ⟨15,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r1_1_2_4 : frontier 4 1 f2436_state_r1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r1_1_2_4 : cutEval 4 f2436_state_r1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_4]
  rfl
def f2436_state_r1_1_2 : CutState := ⟨16,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r1_1_2 : frontier 4 1 f2436_state_r1_1_2 = [f2436_state_r1_1_2_0, f2436_state_r1_1_2_1, f2436_state_r1_1_2_2, f2436_state_r1_1_2_3, f2436_state_r1_1_2_4] := by decide +kernel
theorem f2436_done_r1_1_2 : cutEval 4 f2436_state_r1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2]
  simp [f2436_done_r1_1_2_0, f2436_done_r1_1_2_1, f2436_done_r1_1_2_2, f2436_done_r1_1_2_3, f2436_done_r1_1_2_4]
def f2436_state_r1_1_3_0_0 : CutState := ⟨14,[8706,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_1_3_0_0 : frontier 4 1 f2436_state_r1_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r1_1_3_0_0 : cutEval 4 f2436_state_r1_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_3_0_0]
  rfl
def f2436_state_r1_1_3_0_1_0 : CutState := ⟨13,[9217,8708,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_1_3_0_1_0 : frontier 4 5 f2436_state_r1_1_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r1_1_3_0_1_0 : cutEval 4 f2436_state_r1_1_3_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_1_3_0_1_0]
  rfl
def f2436_state_r1_1_3_0_1_1 : CutState := ⟨13,[9218,8708,4609,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164,292]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_1_3_0_1_1 : frontier 4 1 f2436_state_r1_1_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r1_1_3_0_1_1 : cutEval 4 f2436_state_r1_1_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_3_0_1_1]
  rfl
end ShanDenseSearch
