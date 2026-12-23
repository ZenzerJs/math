import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block30
import F2436Rep1Block33
import F2436Rep1Block35
import F2436Rep1Block36
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_0_3_2 : CutState := ⟨14,[8712,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9248]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r1_1_0_3_2 : frontier 4 3 f2436_state_r1_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_2 : cutEval 4 f2436_state_r1_1_0_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_0_3_2]
  rfl
def f2436_state_r1_1_0_3_3 : CutState := ⟨14,[8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,1104,2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r1_1_0_3_3 : frontier 4 3 f2436_state_r1_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_3 : cutEval 4 f2436_state_r1_1_0_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_0_3_3]
  rfl
def f2436_state_r1_1_0_3_4 : CutState := ⟨14,[4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r1_1_0_3_4 : frontier 4 1 f2436_state_r1_1_0_3_4 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_4 : cutEval 4 f2436_state_r1_1_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_4]
  rfl
def f2436_state_r1_1_0_3 : CutState := ⟨15,[4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9218,9224,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r1_1_0_3 : frontier 4 1 f2436_state_r1_1_0_3 = [f2436_state_r1_1_0_3_0, f2436_state_r1_1_0_3_1, f2436_state_r1_1_0_3_2, f2436_state_r1_1_0_3_3, f2436_state_r1_1_0_3_4] := by decide +kernel
theorem f2436_done_r1_1_0_3 : cutEval 4 f2436_state_r1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3]
  simp [f2436_done_r1_1_0_3_0, f2436_done_r1_1_0_3_1, f2436_done_r1_1_0_3_2, f2436_done_r1_1_0_3_3, f2436_done_r1_1_0_3_4]
def f2436_state_r1_1_0_4 : CutState := ⟨15,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r1_1_0_4 : frontier 4 1 f2436_state_r1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r1_1_0_4 : cutEval 4 f2436_state_r1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_4]
  rfl
def f2436_state_r1_1_0 : CutState := ⟨16,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r1_1_0 : frontier 4 1 f2436_state_r1_1_0 = [f2436_state_r1_1_0_0, f2436_state_r1_1_0_1, f2436_state_r1_1_0_2, f2436_state_r1_1_0_3, f2436_state_r1_1_0_4] := by decide +kernel
theorem f2436_done_r1_1_0 : cutEval 4 f2436_state_r1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0]
  simp [f2436_done_r1_1_0_0, f2436_done_r1_1_0_1, f2436_done_r1_1_0_2, f2436_done_r1_1_0_3, f2436_done_r1_1_0_4]
def f2436_state_r1_1_1_0 : CutState := ⟨15,[4612,8452,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9218,9224]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,1036,2060]),(false,[148,2068]),(false,[164,2084]),(false,[196,2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r1_1_1_0 : frontier 4 4 f2436_state_r1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r1_1_1_0 : cutEval 4 f2436_state_r1_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_1_1_0]
  rfl
def f2436_state_r1_1_1_1_0 : CutState := ⟨14,[8705,4616,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r1_1_1_1_0 : frontier 4 3 f2436_state_r1_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r1_1_1_1_0 : cutEval 4 f2436_state_r1_1_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_1_1_0]
  rfl
end ShanDenseSearch
