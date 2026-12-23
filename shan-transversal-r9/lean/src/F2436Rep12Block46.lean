import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block43
import F2436Rep12Block44
import F2436Rep12Block45
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_0_2_2_0 : CutState := ⟨13,[6145,4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041]),(false,[161,1057]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_0_2_2_0 : frontier 4 1 f2436_state_r12_1_0_2_2_0 = [f2436_state_r12_1_0_2_2_0_0, f2436_state_r12_1_0_2_2_0_1, f2436_state_r12_1_0_2_2_0_2, f2436_state_r12_1_0_2_2_0_3] := by decide +kernel
theorem f2436_done_r12_1_0_2_2_0 : cutEval 4 f2436_state_r12_1_0_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_2_0]
  simp [f2436_done_r12_1_0_2_2_0_0, f2436_done_r12_1_0_2_2_0_1, f2436_done_r12_1_0_2_2_0_2, f2436_done_r12_1_0_2_2_0_3]
def f2436_state_r12_1_0_2_2_1 : CutState := ⟨13,[6148,4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,4114]),(false,[162]),(false,[]),(false,[140,268,1036,8204]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_0_2_2_1 : frontier 4 1 f2436_state_r12_1_0_2_2_1 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_2_1 : cutEval 4 f2436_state_r12_1_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_2_1]
  rfl
def f2436_state_r12_1_0_2_2_2 : CutState := ⟨13,[6160,4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529,1041]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042]),(false,[162]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_0_2_2_2 : frontier 4 2 f2436_state_r12_1_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_2_2 : cutEval 4 f2436_state_r12_1_0_2_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_0_2_2_2]
  rfl
def f2436_state_r12_1_0_2_2_3 : CutState := ⟨13,[4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r12_1_0_2_2_3 : frontier 4 1 f2436_state_r12_1_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_2_3 : cutEval 4 f2436_state_r12_1_0_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_2_3]
  rfl
def f2436_state_r12_1_0_2_2 : CutState := ⟨14,[4640,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r12_1_0_2_2 : frontier 4 1 f2436_state_r12_1_0_2_2 = [f2436_state_r12_1_0_2_2_0, f2436_state_r12_1_0_2_2_1, f2436_state_r12_1_0_2_2_2, f2436_state_r12_1_0_2_2_3] := by decide +kernel
theorem f2436_done_r12_1_0_2_2 : cutEval 4 f2436_state_r12_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_2]
  simp [f2436_done_r12_1_0_2_2_0, f2436_done_r12_1_0_2_2_1, f2436_done_r12_1_0_2_2_2, f2436_done_r12_1_0_2_2_3]
def f2436_state_r12_1_0_2_3 : CutState := ⟨14,[2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_1_0_2_3 : frontier 4 1 f2436_state_r12_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_3 : cutEval 4 f2436_state_r12_1_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_3]
  rfl
def f2436_state_r12_1_0_2 : CutState := ⟨15,[2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624,4640]),(true,[6145,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r12_1_0_2 : frontier 4 1 f2436_state_r12_1_0_2 = [f2436_state_r12_1_0_2_0, f2436_state_r12_1_0_2_1, f2436_state_r12_1_0_2_2, f2436_state_r12_1_0_2_3] := by decide +kernel
theorem f2436_done_r12_1_0_2 : cutEval 4 f2436_state_r12_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2]
  simp [f2436_done_r12_1_0_2_0, f2436_done_r12_1_0_2_1, f2436_done_r12_1_0_2_2, f2436_done_r12_1_0_2_3]
def f2436_state_r12_1_0_3_0 : CutState := ⟨14,[4609,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r12_1_0_3_0 : frontier 4 6 f2436_state_r12_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r12_1_0_3_0 : cutEval 4 f2436_state_r12_1_0_3_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r12_1_0_3_0]
  rfl
end ShanDenseSearch
