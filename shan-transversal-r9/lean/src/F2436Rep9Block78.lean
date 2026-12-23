import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block76
import F2436Rep9Block77
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_1_3_4_0 : CutState := ⟨14,[4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_1_3_4_0 : frontier 4 1 f2436_state_r9_1_3_4_0 = [f2436_state_r9_1_3_4_0_0, f2436_state_r9_1_3_4_0_1, f2436_state_r9_1_3_4_0_2, f2436_state_r9_1_3_4_0_3, f2436_state_r9_1_3_4_0_4] := by decide +kernel
theorem f2436_done_r9_1_3_4_0 : cutEval 4 f2436_state_r9_1_3_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3_4_0]
  simp [f2436_done_r9_1_3_4_0_0, f2436_done_r9_1_3_4_0_1, f2436_done_r9_1_3_4_0_2, f2436_done_r9_1_3_4_0_3, f2436_done_r9_1_3_4_0_4]
def f2436_state_r9_1_3_4_1 : CutState := ⟨14,[4624,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224]),(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_1_3_4_1 : frontier 4 1 f2436_state_r9_1_3_4_1 = [] := by decide +kernel
theorem f2436_done_r9_1_3_4_1 : cutEval 4 f2436_state_r9_1_3_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3_4_1]
  rfl
def f2436_state_r9_1_3_4_2 : CutState := ⟨14,[2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_1_3_4_2 : frontier 4 1 f2436_state_r9_1_3_4_2 = [] := by decide +kernel
theorem f2436_done_r9_1_3_4_2 : cutEval 4 f2436_state_r9_1_3_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3_4_2]
  rfl
def f2436_state_r9_1_3_4 : CutState := ⟨15,[2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_1_3_4 : frontier 4 1 f2436_state_r9_1_3_4 = [f2436_state_r9_1_3_4_0, f2436_state_r9_1_3_4_1, f2436_state_r9_1_3_4_2] := by decide +kernel
theorem f2436_done_r9_1_3_4 : cutEval 4 f2436_state_r9_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3_4]
  simp [f2436_done_r9_1_3_4_0, f2436_done_r9_1_3_4_1, f2436_done_r9_1_3_4_2]
def f2436_state_r9_1_3_5 : CutState := ⟨15,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r9_1_3_5 : frontier 4 1 f2436_state_r9_1_3_5 = [] := by decide +kernel
theorem f2436_done_r9_1_3_5 : cutEval 4 f2436_state_r9_1_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3_5]
  rfl
def f2436_state_r9_1_3 : CutState := ⟨16,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r9_1_3 : frontier 4 1 f2436_state_r9_1_3 = [f2436_state_r9_1_3_0, f2436_state_r9_1_3_1, f2436_state_r9_1_3_2, f2436_state_r9_1_3_3, f2436_state_r9_1_3_4, f2436_state_r9_1_3_5] := by decide +kernel
theorem f2436_done_r9_1_3 : cutEval 4 f2436_state_r9_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_3]
  simp [f2436_done_r9_1_3_0, f2436_done_r9_1_3_1, f2436_done_r9_1_3_2, f2436_done_r9_1_3_3, f2436_done_r9_1_3_4, f2436_done_r9_1_3_5]
def f2436_state_r9_1_4_0 : CutState := ⟨15,[2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4640]),(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r9_1_4_0 : frontier 4 4 f2436_state_r9_1_4_0 = [] := by decide +kernel
theorem f2436_done_r9_1_4_0 : cutEval 4 f2436_state_r9_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_1_4_0]
  rfl
def f2436_state_r9_1_4_1 : CutState := ⟨15,[2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r9_1_4_1 : frontier 4 4 f2436_state_r9_1_4_1 = [] := by decide +kernel
theorem f2436_done_r9_1_4_1 : cutEval 4 f2436_state_r9_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_1_4_1]
  rfl
end ShanDenseSearch
