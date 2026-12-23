import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block61
import F2436Rep3Block63
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_1_3_4 : CutState := ⟨13,[8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_0_1_3_4 : frontier 4 1 f2436_state_r3_1_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r3_1_0_1_3_4 : cutEval 4 f2436_state_r3_1_0_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_1_3_4]
  rfl
def f2436_state_r3_1_0_1_3 : CutState := ⟨14,[8736,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_0_1_3 : frontier 4 1 f2436_state_r3_1_0_1_3 = [f2436_state_r3_1_0_1_3_0, f2436_state_r3_1_0_1_3_1, f2436_state_r3_1_0_1_3_2, f2436_state_r3_1_0_1_3_3, f2436_state_r3_1_0_1_3_4] := by decide +kernel
theorem f2436_done_r3_1_0_1_3 : cutEval 4 f2436_state_r3_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_1_3]
  simp [f2436_done_r3_1_0_1_3_0, f2436_done_r3_1_0_1_3_1, f2436_done_r3_1_0_1_3_2, f2436_done_r3_1_0_1_3_3, f2436_done_r3_1_0_1_3_4]
def f2436_state_r3_1_0_1_4 : CutState := ⟨14,[4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r3_1_0_1_4 : frontier 4 1 f2436_state_r3_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_0_1_4 : cutEval 4 f2436_state_r3_1_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_1_4]
  rfl
def f2436_state_r3_1_0_1 : CutState := ⟨15,[4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[6145,6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r3_1_0_1 : frontier 4 1 f2436_state_r3_1_0_1 = [f2436_state_r3_1_0_1_0, f2436_state_r3_1_0_1_1, f2436_state_r3_1_0_1_2, f2436_state_r3_1_0_1_3, f2436_state_r3_1_0_1_4] := by decide +kernel
theorem f2436_done_r3_1_0_1 : cutEval 4 f2436_state_r3_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_1]
  simp [f2436_done_r3_1_0_1_0, f2436_done_r3_1_0_1_1, f2436_done_r3_1_0_1_2, f2436_done_r3_1_0_1_3, f2436_done_r3_1_0_1_4]
def f2436_state_r3_1_0_2_0 : CutState := ⟨14,[8706,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_0_2_0 : frontier 4 3 f2436_state_r3_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_0 : cutEval 4 f2436_state_r3_1_0_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_0_2_0]
  rfl
def f2436_state_r3_1_0_2_1_0_0 : CutState := ⟨12,[10248,6145,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[336,2128,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_0_2_1_0_0 : frontier 4 4 f2436_state_r3_1_0_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_0_0 : cutEval 4 f2436_state_r3_1_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_2_1_0_0]
  rfl
def f2436_state_r3_1_0_2_1_0_1 : CutState := ⟨12,[10256,6145,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,522,1034,4106,8202]),(false,[1042]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[2084]),(false,[196,324,2116]),(false,[208,336,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_0_2_1_0_1 : frontier 4 1 f2436_state_r3_1_0_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_0_1 : cutEval 4 f2436_state_r3_1_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_0_1]
  rfl
def f2436_state_r3_1_0_2_1_0_2 : CutState := ⟨12,[10272,6145,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[276,2068]),(false,[4132]),(false,[196,324,2116]),(false,[336,2128,8272]),(false,[224,608,1120,4192])],0,11⟩
theorem f2436_children_r3_1_0_2_1_0_2 : frontier 4 4 f2436_state_r3_1_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_0_2 : cutEval 4 f2436_state_r3_1_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_2_1_0_2]
  rfl
end ShanDenseSearch
