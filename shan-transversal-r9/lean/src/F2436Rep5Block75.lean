import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block74
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_3_1_4 : CutState := ⟨14,[2564,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r5_1_3_1_4 : frontier 4 1 f2436_state_r5_1_3_1_4 = [] := by decide +kernel
theorem f2436_done_r5_1_3_1_4 : cutEval 4 f2436_state_r5_1_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_3_1_4]
  rfl
def f2436_state_r5_1_3_1 : CutState := ⟨15,[2564,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r5_1_3_1 : frontier 4 1 f2436_state_r5_1_3_1 = [f2436_state_r5_1_3_1_0, f2436_state_r5_1_3_1_1, f2436_state_r5_1_3_1_2, f2436_state_r5_1_3_1_3, f2436_state_r5_1_3_1_4] := by decide +kernel
theorem f2436_done_r5_1_3_1 : cutEval 4 f2436_state_r5_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_3_1]
  simp [f2436_done_r5_1_3_1_0, f2436_done_r5_1_3_1_1, f2436_done_r5_1_3_1_2, f2436_done_r5_1_3_1_3, f2436_done_r5_1_3_1_4]
def f2436_state_r5_1_3_2_0 : CutState := ⟨14,[8705,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[10244,10272]),(false,[145,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r5_1_3_2_0 : frontier 4 3 f2436_state_r5_1_3_2_0 = [] := by decide +kernel
theorem f2436_done_r5_1_3_2_0 : cutEval 4 f2436_state_r5_1_3_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_3_2_0]
  rfl
def f2436_state_r5_1_3_2_1 : CutState := ⟨14,[8706,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r5_1_3_2_1 : frontier 4 3 f2436_state_r5_1_3_2_1 = [] := by decide +kernel
theorem f2436_done_r5_1_3_2_1 : cutEval 4 f2436_state_r5_1_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_3_2_1]
  rfl
def f2436_state_r5_1_3_2_2 : CutState := ⟨14,[8708,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r5_1_3_2_2 : frontier 4 6 f2436_state_r5_1_3_2_2 = [] := by decide +kernel
theorem f2436_done_r5_1_3_2_2 : cutEval 4 f2436_state_r5_1_3_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_1_3_2_2]
  rfl
def f2436_state_r5_1_3_2_3 : CutState := ⟨14,[8736,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[10241,10244]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[2144])],2,11⟩
theorem f2436_children_r5_1_3_2_3 : frontier 4 5 f2436_state_r5_1_3_2_3 = [] := by decide +kernel
theorem f2436_done_r5_1_3_2_3 : cutEval 4 f2436_state_r5_1_3_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_1_3_2_3]
  rfl
def f2436_state_r5_1_3_2_4 : CutState := ⟨14,[2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r5_1_3_2_4 : frontier 4 1 f2436_state_r5_1_3_2_4 = [] := by decide +kernel
theorem f2436_done_r5_1_3_2_4 : cutEval 4 f2436_state_r5_1_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_3_2_4]
  rfl
def f2436_state_r5_1_3_2 : CutState := ⟨15,[2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r5_1_3_2 : frontier 4 1 f2436_state_r5_1_3_2 = [f2436_state_r5_1_3_2_0, f2436_state_r5_1_3_2_1, f2436_state_r5_1_3_2_2, f2436_state_r5_1_3_2_3, f2436_state_r5_1_3_2_4] := by decide +kernel
theorem f2436_done_r5_1_3_2 : cutEval 4 f2436_state_r5_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_3_2]
  simp [f2436_done_r5_1_3_2_0, f2436_done_r5_1_3_2_1, f2436_done_r5_1_3_2_2, f2436_done_r5_1_3_2_3, f2436_done_r5_1_3_2_4]
end ShanDenseSearch
