import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block28
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_0_2_1 : CutState := ⟨14,[9224,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[545,1057,2081,4129]),(false,[138,522,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[324,2116,8260]),(false,[208,336,1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r2_1_0_2_1 : frontier 4 1 f2436_state_r2_1_0_2_1 = [f2436_state_r2_1_0_2_1_0, f2436_state_r2_1_0_2_1_1, f2436_state_r2_1_0_2_1_2, f2436_state_r2_1_0_2_1_3] := by decide +kernel
theorem f2436_done_r2_1_0_2_1 : cutEval 4 f2436_state_r2_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_0_2_1]
  simp [f2436_done_r2_1_0_2_1_0, f2436_done_r2_1_0_2_1_1, f2436_done_r2_1_0_2_1_2, f2436_done_r2_1_0_2_1_3]
def f2436_state_r2_1_0_2_2 : CutState := ⟨14,[9232,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10244,10248,10272]),(false,[145,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146]),(false,[162,546,1058]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,8260]),(false,[208,336,2128]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_1_0_2_2 : frontier 4 3 f2436_state_r2_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r2_1_0_2_2 : cutEval 4 f2436_state_r2_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_0_2_2]
  rfl
def f2436_state_r2_1_0_2_3 : CutState := ⟨14,[4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_1_0_2_3 : frontier 4 1 f2436_state_r2_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r2_1_0_2_3 : cutEval 4 f2436_state_r2_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_0_2_3]
  rfl
def f2436_state_r2_1_0_2 : CutState := ⟨15,[4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_1_0_2 : frontier 4 1 f2436_state_r2_1_0_2 = [f2436_state_r2_1_0_2_0, f2436_state_r2_1_0_2_1, f2436_state_r2_1_0_2_2, f2436_state_r2_1_0_2_3] := by decide +kernel
theorem f2436_done_r2_1_0_2 : cutEval 4 f2436_state_r2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_0_2]
  simp [f2436_done_r2_1_0_2_0, f2436_done_r2_1_0_2_1, f2436_done_r2_1_0_2_2, f2436_done_r2_1_0_2_3]
def f2436_state_r2_1_0_3_0 : CutState := ⟨14,[9218,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_0_3_0 : frontier 4 3 f2436_state_r2_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r2_1_0_3_0 : cutEval 4 f2436_state_r2_1_0_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_0_3_0]
  rfl
def f2436_state_r2_1_0_3_1_0 : CutState := ⟨13,[6145,9224,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[529,1041]),(false,[161,1057]),(false,[138,522,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[324,2116]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r2_1_0_3_1_0 : frontier 4 5 f2436_state_r2_1_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r2_1_0_3_1_0 : cutEval 4 f2436_state_r2_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_1_0_3_1_0]
  rfl
def f2436_state_r2_1_0_3_1_1 : CutState := ⟨13,[6148,9224,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146,530,4114]),(false,[162]),(false,[]),(false,[140,268,524]),(false,[]),(false,[164,292,8228]),(false,[324,8260]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r2_1_0_3_1_1 : frontier 4 1 f2436_state_r2_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r2_1_0_3_1_1 : cutEval 4 f2436_state_r2_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_0_3_1_1]
  rfl
def f2436_state_r2_1_0_3_1_2 : CutState := ⟨13,[6152,9224,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,524]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[324,2116,8260]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r2_1_0_3_1_2 : frontier 4 2 f2436_state_r2_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r2_1_0_3_1_2 : cutEval 4 f2436_state_r2_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_1_0_3_1_2]
  rfl
end ShanDenseSearch
