import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block56
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_0_2_1_1_1 : CutState := ⟨12,[10272,6152,9220,8712,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,546,1058]),(false,[194,1090,8258]),(false,[140,268]),(false,[276,2068]),(false,[164,292,4132]),(false,[196,324,2116]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r0_1_0_2_1_1_1 : frontier 4 4 f2436_state_r0_1_0_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_1_1_1 : cutEval 4 f2436_state_r0_1_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_1_0_2_1_1_1]
  rfl
def f2436_state_r0_1_0_2_1_1_2 : CutState := ⟨12,[6152,9220,8712,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[194,1090,8258]),(false,[140,268]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r0_1_0_2_1_1_2 : frontier 4 1 f2436_state_r0_1_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_1_1_2 : cutEval 4 f2436_state_r0_1_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2_1_1_2]
  rfl
def f2436_state_r0_1_0_2_1_1 : CutState := ⟨13,[6152,9220,8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[194,1090,8258]),(false,[140,268]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r0_1_0_2_1_1 : frontier 4 1 f2436_state_r0_1_0_2_1_1 = [f2436_state_r0_1_0_2_1_1_0, f2436_state_r0_1_0_2_1_1_1, f2436_state_r0_1_0_2_1_1_2] := by decide +kernel
theorem f2436_done_r0_1_0_2_1_1 : cutEval 4 f2436_state_r0_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2_1_1]
  simp [f2436_done_r0_1_0_2_1_1_0, f2436_done_r0_1_0_2_1_1_1, f2436_done_r0_1_0_2_1_1_2]
def f2436_state_r0_1_0_2_1_2 : CutState := ⟨13,[9220,8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_2_1_2 : frontier 4 1 f2436_state_r0_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_1_2 : cutEval 4 f2436_state_r0_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2_1_2]
  rfl
def f2436_state_r0_1_0_2_1 : CutState := ⟨14,[9220,8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_2_1 : frontier 4 1 f2436_state_r0_1_0_2_1 = [f2436_state_r0_1_0_2_1_0, f2436_state_r0_1_0_2_1_1, f2436_state_r0_1_0_2_1_2] := by decide +kernel
theorem f2436_done_r0_1_0_2_1 : cutEval 4 f2436_state_r0_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2_1]
  simp [f2436_done_r0_1_0_2_1_0, f2436_done_r0_1_0_2_1_1, f2436_done_r0_1_0_2_1_2]
def f2436_state_r0_1_0_2_2 : CutState := ⟨14,[9232,8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10244,10272]),(false,[145,529,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,4114]),(false,[162,546,1058,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292,8228]),(false,[196,324,2116,8260]),(false,[592]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_1_0_2_2 : frontier 4 3 f2436_state_r0_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_2 : cutEval 4 f2436_state_r0_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_2_2]
  rfl
def f2436_state_r0_1_0_2_3 : CutState := ⟨14,[9248,8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10244,10256]),(false,[145,529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,8210]),(false,[162,546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276,8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r0_1_0_2_3 : frontier 4 3 f2436_state_r0_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_3 : cutEval 4 f2436_state_r0_1_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_1_0_2_3]
  rfl
def f2436_state_r0_1_0_2_4 : CutState := ⟨14,[8712,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_1_0_2_4 : frontier 4 1 f2436_state_r0_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r0_1_0_2_4 : cutEval 4 f2436_state_r0_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_0_2_4]
  rfl
end ShanDenseSearch
