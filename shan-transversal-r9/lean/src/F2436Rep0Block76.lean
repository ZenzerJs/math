import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block71
import F2436Rep0Block72
import F2436Rep0Block75
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_3_4_0 : CutState := ⟨14,[9217,8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10244,10248]),(false,[145,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_1_3_4_0 : frontier 4 3 f2436_state_r0_1_3_4_0 = [] := by decide +kernel
theorem f2436_done_r0_1_3_4_0 : cutEval 4 f2436_state_r0_1_3_4_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_4_0]
  rfl
def f2436_state_r0_1_3_4_1 : CutState := ⟨14,[9218,8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[530]),(false,[162]),(false,[194,578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_1_3_4_1 : frontier 4 3 f2436_state_r0_1_3_4_1 = [] := by decide +kernel
theorem f2436_done_r0_1_3_4_1 : cutEval 4 f2436_state_r0_1_3_4_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_4_1]
  rfl
def f2436_state_r0_1_3_4_2 : CutState := ⟨14,[9220,8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10241,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,8258]),(false,[140,268,524,2060,4108]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,1104]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r0_1_3_4_2 : frontier 4 5 f2436_state_r0_1_3_4_2 = [] := by decide +kernel
theorem f2436_done_r0_1_3_4_2 : cutEval 4 f2436_state_r0_1_3_4_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_3_4_2]
  rfl
def f2436_state_r0_1_3_4_3 : CutState := ⟨14,[9224,8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10241,10244]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,2060,4108]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_1_3_4_3 : frontier 4 3 f2436_state_r0_1_3_4_3 = [] := by decide +kernel
theorem f2436_done_r0_1_3_4_3 : cutEval 4 f2436_state_r0_1_3_4_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_3_4_3]
  rfl
def f2436_state_r0_1_3_4_4 : CutState := ⟨14,[8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],3,11⟩
theorem f2436_children_r0_1_3_4_4 : frontier 4 1 f2436_state_r0_1_3_4_4 = [] := by decide +kernel
theorem f2436_done_r0_1_3_4_4 : cutEval 4 f2436_state_r0_1_3_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_4_4]
  rfl
def f2436_state_r0_1_3_4 : CutState := ⟨15,[8736,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164,8260]),(false,[592,1104]),(false,[224,352,1120,2144])],3,11⟩
theorem f2436_children_r0_1_3_4 : frontier 4 1 f2436_state_r0_1_3_4 = [f2436_state_r0_1_3_4_0, f2436_state_r0_1_3_4_1, f2436_state_r0_1_3_4_2, f2436_state_r0_1_3_4_3, f2436_state_r0_1_3_4_4] := by decide +kernel
theorem f2436_done_r0_1_3_4 : cutEval 4 f2436_state_r0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_4]
  simp [f2436_done_r0_1_3_4_0, f2436_done_r0_1_3_4_1, f2436_done_r0_1_3_4_2, f2436_done_r0_1_3_4_3, f2436_done_r0_1_3_4_4]
def f2436_state_r0_1_3_5 : CutState := ⟨15,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r0_1_3_5 : frontier 4 1 f2436_state_r0_1_3_5 = [] := by decide +kernel
theorem f2436_done_r0_1_3_5 : cutEval 4 f2436_state_r0_1_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3_5]
  rfl
def f2436_state_r0_1_3 : CutState := ⟨16,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r0_1_3 : frontier 4 1 f2436_state_r0_1_3 = [f2436_state_r0_1_3_0, f2436_state_r0_1_3_1, f2436_state_r0_1_3_2, f2436_state_r0_1_3_3, f2436_state_r0_1_3_4, f2436_state_r0_1_3_5] := by decide +kernel
theorem f2436_done_r0_1_3 : cutEval 4 f2436_state_r0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_3]
  simp [f2436_done_r0_1_3_0, f2436_done_r0_1_3_1, f2436_done_r0_1_3_2, f2436_done_r0_1_3_3, f2436_done_r0_1_3_4, f2436_done_r0_1_3_5]
end ShanDenseSearch
