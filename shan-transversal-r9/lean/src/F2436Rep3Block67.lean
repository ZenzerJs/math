import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block66
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_2_2_0_2 : CutState := ⟨12,[10272,6145,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[276,2068,8212]),(false,[4132]),(false,[196,324,2116]),(false,[8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r3_1_0_2_2_0_2 : frontier 4 5 f2436_state_r3_1_0_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_0_2 : cutEval 4 f2436_state_r3_1_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_1_0_2_2_0_2]
  rfl
def f2436_state_r3_1_0_2_2_0_3 : CutState := ⟨12,[6145,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_1_0_2_2_0_3 : frontier 4 1 f2436_state_r3_1_0_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_0_3 : cutEval 4 f2436_state_r3_1_0_2_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_0_3]
  rfl
def f2436_state_r3_1_0_2_2_0 : CutState := ⟨13,[6145,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_1_0_2_2_0 : frontier 4 1 f2436_state_r3_1_0_2_2_0 = [f2436_state_r3_1_0_2_2_0_0, f2436_state_r3_1_0_2_2_0_1, f2436_state_r3_1_0_2_2_0_2, f2436_state_r3_1_0_2_2_0_3] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_0 : cutEval 4 f2436_state_r3_1_0_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_0]
  simp [f2436_done_r3_1_0_2_2_0_0, f2436_done_r3_1_0_2_2_0_1, f2436_done_r3_1_0_2_2_0_2, f2436_done_r3_1_0_2_2_0_3]
def f2436_state_r3_1_0_2_2_1 : CutState := ⟨13,[6148,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146]),(false,[162,546,4130]),(false,[]),(false,[140,268,1036]),(false,[148,276,8212]),(false,[]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_1_0_2_2_1 : frontier 4 1 f2436_state_r3_1_0_2_2_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_1 : cutEval 4 f2436_state_r3_1_0_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_1]
  rfl
def f2436_state_r3_1_0_2_2_2 : CutState := ⟨13,[6152,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r3_1_0_2_2_2 : frontier 4 5 f2436_state_r3_1_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_2 : cutEval 4 f2436_state_r3_1_0_2_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_1_0_2_2_2]
  rfl
def f2436_state_r3_1_0_2_2_3 : CutState := ⟨13,[6176,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,2065]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[146]),(false,[162,546,1058]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,8260]),(false,[]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_1_0_2_2_3 : frontier 4 1 f2436_state_r3_1_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_3 : cutEval 4 f2436_state_r3_1_0_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_3]
  rfl
def f2436_state_r3_1_0_2_2_4 : CutState := ⟨13,[8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r3_1_0_2_2_4 : frontier 4 1 f2436_state_r3_1_0_2_2_4 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_4 : cutEval 4 f2436_state_r3_1_0_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_4]
  rfl
def f2436_state_r3_1_0_2_2 : CutState := ⟨14,[8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r3_1_0_2_2 : frontier 4 1 f2436_state_r3_1_0_2_2 = [f2436_state_r3_1_0_2_2_0, f2436_state_r3_1_0_2_2_1, f2436_state_r3_1_0_2_2_2, f2436_state_r3_1_0_2_2_3, f2436_state_r3_1_0_2_2_4] := by decide +kernel
theorem f2436_done_r3_1_0_2_2 : cutEval 4 f2436_state_r3_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2]
  simp [f2436_done_r3_1_0_2_2_0, f2436_done_r3_1_0_2_2_1, f2436_done_r3_1_0_2_2_2, f2436_done_r3_1_0_2_2_3, f2436_done_r3_1_0_2_2_4]
end ShanDenseSearch
