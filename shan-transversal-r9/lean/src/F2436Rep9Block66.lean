import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block60
import F2436Rep9Block62
import F2436Rep9Block63
import F2436Rep9Block64
import F2436Rep9Block65
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_1_0 : CutState := ⟨16,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4616,4624,4640]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r9_1_0 : frontier 4 1 f2436_state_r9_1_0 = [f2436_state_r9_1_0_0, f2436_state_r9_1_0_1, f2436_state_r9_1_0_2, f2436_state_r9_1_0_3, f2436_state_r9_1_0_4, f2436_state_r9_1_0_5] := by decide +kernel
theorem f2436_done_r9_1_0 : cutEval 4 f2436_state_r9_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_0]
  simp [f2436_done_r9_1_0_0, f2436_done_r9_1_0_1, f2436_done_r9_1_0_2, f2436_done_r9_1_0_3, f2436_done_r9_1_0_4, f2436_done_r9_1_0_5]
def f2436_state_r9_1_1_0 : CutState := ⟨15,[2561,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_1_1_0 : frontier 4 4 f2436_state_r9_1_1_0 = [] := by decide +kernel
theorem f2436_done_r9_1_1_0 : cutEval 4 f2436_state_r9_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_1_1_0]
  rfl
def f2436_state_r9_1_1_1 : CutState := ⟨15,[2564,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[]),(false,[]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_1_1_1 : frontier 4 1 f2436_state_r9_1_1_1 = [] := by decide +kernel
theorem f2436_done_r9_1_1_1 : cutEval 4 f2436_state_r9_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_1_1]
  rfl
def f2436_state_r9_1_1_2 : CutState := ⟨15,[2568,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r9_1_1_2 : frontier 4 5 f2436_state_r9_1_1_2 = [] := by decide +kernel
theorem f2436_done_r9_1_1_2 : cutEval 4 f2436_state_r9_1_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_1_2]
  rfl
def f2436_state_r9_1_1_3 : CutState := ⟨15,[2576,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r9_1_1_3 : frontier 4 5 f2436_state_r9_1_1_3 = [] := by decide +kernel
theorem f2436_done_r9_1_1_3 : cutEval 4 f2436_state_r9_1_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_1_3]
  rfl
def f2436_state_r9_1_1_4 : CutState := ⟨15,[2592,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r9_1_1_4 : frontier 4 5 f2436_state_r9_1_1_4 = [] := by decide +kernel
theorem f2436_done_r9_1_1_4 : cutEval 4 f2436_state_r9_1_1_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_1_4]
  rfl
def f2436_state_r9_1_1_5 : CutState := ⟨15,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r9_1_1_5 : frontier 4 1 f2436_state_r9_1_1_5 = [] := by decide +kernel
theorem f2436_done_r9_1_1_5 : cutEval 4 f2436_state_r9_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_1_5]
  rfl
def f2436_state_r9_1_1 : CutState := ⟨16,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r9_1_1 : frontier 4 1 f2436_state_r9_1_1 = [f2436_state_r9_1_1_0, f2436_state_r9_1_1_1, f2436_state_r9_1_1_2, f2436_state_r9_1_1_3, f2436_state_r9_1_1_4, f2436_state_r9_1_1_5] := by decide +kernel
theorem f2436_done_r9_1_1 : cutEval 4 f2436_state_r9_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_1]
  simp [f2436_done_r9_1_1_0, f2436_done_r9_1_1_1, f2436_done_r9_1_1_2, f2436_done_r9_1_1_3, f2436_done_r9_1_1_4, f2436_done_r9_1_1_5]
end ShanDenseSearch
