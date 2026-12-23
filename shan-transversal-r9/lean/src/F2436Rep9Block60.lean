import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block59
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_1_0_0_0_3 : CutState := ⟨13,[9232,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,4113]),(false,[1057,4129]),(false,[138,1034,8202]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116]),(false,[292,8228]),(false,[2116]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_1_0_0_0_3 : frontier 4 2 f2436_state_r9_1_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_0_3 : cutEval 4 f2436_state_r9_1_0_0_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_1_0_0_0_3]
  rfl
def f2436_state_r9_1_0_0_0_4 : CutState := ⟨13,[9248,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[1041,4113]),(false,[161,4129]),(false,[138,1034,8202]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[276,8212]),(false,[164,292,2084,4132]),(false,[2116]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_1_0_0_0_4 : frontier 4 2 f2436_state_r9_1_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_0_4 : cutEval 4 f2436_state_r9_1_0_0_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_1_0_0_0_4]
  rfl
def f2436_state_r9_1_0_0_0_5 : CutState := ⟨13,[4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_1_0_0_0_5 : frontier 4 1 f2436_state_r9_1_0_0_0_5 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_0_5 : cutEval 4 f2436_state_r9_1_0_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_0_0_0_5]
  rfl
def f2436_state_r9_1_0_0_0 : CutState := ⟨14,[4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_1_0_0_0 : frontier 4 1 f2436_state_r9_1_0_0_0 = [f2436_state_r9_1_0_0_0_0, f2436_state_r9_1_0_0_0_1, f2436_state_r9_1_0_0_0_2, f2436_state_r9_1_0_0_0_3, f2436_state_r9_1_0_0_0_4, f2436_state_r9_1_0_0_0_5] := by decide +kernel
theorem f2436_done_r9_1_0_0_0 : cutEval 4 f2436_state_r9_1_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_0_0_0]
  simp [f2436_done_r9_1_0_0_0_0, f2436_done_r9_1_0_0_0_1, f2436_done_r9_1_0_0_0_2, f2436_done_r9_1_0_0_0_3, f2436_done_r9_1_0_0_0_4, f2436_done_r9_1_0_0_0_5]
def f2436_state_r9_1_0_0_1 : CutState := ⟨14,[4624,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[10244,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_1_0_0_1 : frontier 4 5 f2436_state_r9_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_1 : cutEval 4 f2436_state_r9_1_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_0_0_1]
  rfl
def f2436_state_r9_1_0_0_2 : CutState := ⟨14,[4640,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r9_1_0_0_2 : frontier 4 5 f2436_state_r9_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_2 : cutEval 4 f2436_state_r9_1_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_0_0_2]
  rfl
def f2436_state_r9_1_0_0_3 : CutState := ⟨14,[2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_1_0_0_3 : frontier 4 1 f2436_state_r9_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r9_1_0_0_3 : cutEval 4 f2436_state_r9_1_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_0_0_3]
  rfl
def f2436_state_r9_1_0_0 : CutState := ⟨15,[2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4616,4624,4640]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_1_0_0 : frontier 4 1 f2436_state_r9_1_0_0 = [f2436_state_r9_1_0_0_0, f2436_state_r9_1_0_0_1, f2436_state_r9_1_0_0_2, f2436_state_r9_1_0_0_3] := by decide +kernel
theorem f2436_done_r9_1_0_0 : cutEval 4 f2436_state_r9_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_0_0]
  simp [f2436_done_r9_1_0_0_0, f2436_done_r9_1_0_0_1, f2436_done_r9_1_0_0_2, f2436_done_r9_1_0_0_3]
end ShanDenseSearch
