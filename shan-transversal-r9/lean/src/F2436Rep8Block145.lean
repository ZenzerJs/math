import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block140
import F2436Rep8Block141
import F2436Rep8Block142
import F2436Rep8Block143
import F2436Rep8Block144
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_4_3_2_5 : CutState := ⟨13,[8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_1_4_3_2_5 : frontier 4 1 f2436_state_r8_1_4_3_2_5 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_2_5 : cutEval 4 f2436_state_r8_1_4_3_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2_5]
  rfl
def f2436_state_r8_1_4_3_2 : CutState := ⟨14,[8708,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r8_1_4_3_2 : frontier 4 1 f2436_state_r8_1_4_3_2 = [f2436_state_r8_1_4_3_2_0, f2436_state_r8_1_4_3_2_1, f2436_state_r8_1_4_3_2_2, f2436_state_r8_1_4_3_2_3, f2436_state_r8_1_4_3_2_4, f2436_state_r8_1_4_3_2_5] := by decide +kernel
theorem f2436_done_r8_1_4_3_2 : cutEval 4 f2436_state_r8_1_4_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_2]
  simp [f2436_done_r8_1_4_3_2_0, f2436_done_r8_1_4_3_2_1, f2436_done_r8_1_4_3_2_2, f2436_done_r8_1_4_3_2_3, f2436_done_r8_1_4_3_2_4, f2436_done_r8_1_4_3_2_5]
def f2436_state_r8_1_4_3_3 : CutState := ⟨14,[8720,4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[2128,4176]),(false,[1120])],2,11⟩
theorem f2436_children_r8_1_4_3_3 : frontier 4 4 f2436_state_r8_1_4_3_3 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_3 : cutEval 4 f2436_state_r8_1_4_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_3_3]
  rfl
def f2436_state_r8_1_4_3_4 : CutState := ⟨14,[4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r8_1_4_3_4 : frontier 4 1 f2436_state_r8_1_4_3_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_3_4 : cutEval 4 f2436_state_r8_1_4_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3_4]
  rfl
def f2436_state_r8_1_4_3 : CutState := ⟨15,[4616,2592,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r8_1_4_3 : frontier 4 1 f2436_state_r8_1_4_3 = [f2436_state_r8_1_4_3_0, f2436_state_r8_1_4_3_1, f2436_state_r8_1_4_3_2, f2436_state_r8_1_4_3_3, f2436_state_r8_1_4_3_4] := by decide +kernel
theorem f2436_done_r8_1_4_3 : cutEval 4 f2436_state_r8_1_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_3]
  simp [f2436_done_r8_1_4_3_0, f2436_done_r8_1_4_3_1, f2436_done_r8_1_4_3_2, f2436_done_r8_1_4_3_3, f2436_done_r8_1_4_3_4]
def f2436_state_r8_1_4_4 : CutState := ⟨15,[4624,2592,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9224,9232]),(true,[10241,10244,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120,4192])],3,11⟩
theorem f2436_children_r8_1_4_4 : frontier 4 4 f2436_state_r8_1_4_4 = [] := by decide +kernel
theorem f2436_done_r8_1_4_4 : cutEval 4 f2436_state_r8_1_4_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_4_4]
  rfl
def f2436_state_r8_1_4_5 : CutState := ⟨15,[2592,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,11⟩
theorem f2436_children_r8_1_4_5 : frontier 4 1 f2436_state_r8_1_4_5 = [] := by decide +kernel
theorem f2436_done_r8_1_4_5 : cutEval 4 f2436_state_r8_1_4_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4_5]
  rfl
def f2436_state_r8_1_4 : CutState := ⟨16,[2592,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616,4624]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,11⟩
theorem f2436_children_r8_1_4 : frontier 4 1 f2436_state_r8_1_4 = [f2436_state_r8_1_4_0, f2436_state_r8_1_4_1, f2436_state_r8_1_4_2, f2436_state_r8_1_4_3, f2436_state_r8_1_4_4, f2436_state_r8_1_4_5] := by decide +kernel
theorem f2436_done_r8_1_4 : cutEval 4 f2436_state_r8_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_4]
  simp [f2436_done_r8_1_4_0, f2436_done_r8_1_4_1, f2436_done_r8_1_4_2, f2436_done_r8_1_4_3, f2436_done_r8_1_4_4, f2436_done_r8_1_4_5]
end ShanDenseSearch
