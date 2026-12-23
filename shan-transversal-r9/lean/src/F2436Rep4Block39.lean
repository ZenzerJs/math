import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_0_2_1_1 : CutState := ⟨13,[9224,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(false,[145,1041,2065]),(false,[545,1057,2081,4129]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[324,2116]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_1_0_2_1_1 : frontier 4 1 f2436_state_r4_1_0_2_1_1 = [f2436_state_r4_1_0_2_1_1_0, f2436_state_r4_1_0_2_1_1_1, f2436_state_r4_1_0_2_1_1_2, f2436_state_r4_1_0_2_1_1_3] := by decide +kernel
theorem f2436_done_r4_1_0_2_1_1 : cutEval 4 f2436_state_r4_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2_1_1]
  simp [f2436_done_r4_1_0_2_1_1_0, f2436_done_r4_1_0_2_1_1_1, f2436_done_r4_1_0_2_1_1_2, f2436_done_r4_1_0_2_1_1_3]
def f2436_state_r4_1_0_2_1_2 : CutState := ⟨13,[9232,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276,2068]),(false,[]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r4_1_0_2_1_2 : frontier 4 1 f2436_state_r4_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_2_1_2 : cutEval 4 f2436_state_r4_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2_1_2]
  rfl
def f2436_state_r4_1_0_2_1_3 : CutState := ⟨13,[8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_2_1_3 : frontier 4 1 f2436_state_r4_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_2_1_3 : cutEval 4 f2436_state_r4_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2_1_3]
  rfl
def f2436_state_r4_1_0_2_1 : CutState := ⟨14,[8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_2_1 : frontier 4 1 f2436_state_r4_1_0_2_1 = [f2436_state_r4_1_0_2_1_0, f2436_state_r4_1_0_2_1_1, f2436_state_r4_1_0_2_1_2, f2436_state_r4_1_0_2_1_3] := by decide +kernel
theorem f2436_done_r4_1_0_2_1 : cutEval 4 f2436_state_r4_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2_1]
  simp [f2436_done_r4_1_0_2_1_0, f2436_done_r4_1_0_2_1_1, f2436_done_r4_1_0_2_1_2, f2436_done_r4_1_0_2_1_3]
def f2436_state_r4_1_0_2_2 : CutState := ⟨14,[8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_1_0_2_2 : frontier 4 3 f2436_state_r4_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r4_1_0_2_2 : cutEval 4 f2436_state_r4_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_1_0_2_2]
  rfl
def f2436_state_r4_1_0_2_3 : CutState := ⟨14,[8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_0_2_3 : frontier 4 6 f2436_state_r4_1_0_2_3 = [] := by decide +kernel
theorem f2436_done_r4_1_0_2_3 : cutEval 4 f2436_state_r4_1_0_2_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_1_0_2_3]
  rfl
def f2436_state_r4_1_0_2_4 : CutState := ⟨14,[4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r4_1_0_2_4 : frontier 4 1 f2436_state_r4_1_0_2_4 = [] := by decide +kernel
theorem f2436_done_r4_1_0_2_4 : cutEval 4 f2436_state_r4_1_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2_4]
  rfl
def f2436_state_r4_1_0_2 : CutState := ⟨15,[4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9224,9232]),(true,[6145,6148,6152,6176]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r4_1_0_2 : frontier 4 1 f2436_state_r4_1_0_2 = [f2436_state_r4_1_0_2_0, f2436_state_r4_1_0_2_1, f2436_state_r4_1_0_2_2, f2436_state_r4_1_0_2_3, f2436_state_r4_1_0_2_4] := by decide +kernel
theorem f2436_done_r4_1_0_2 : cutEval 4 f2436_state_r4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_0_2]
  simp [f2436_done_r4_1_0_2_0, f2436_done_r4_1_0_2_1, f2436_done_r4_1_0_2_2, f2436_done_r4_1_0_2_3, f2436_done_r4_1_0_2_4]
end ShanDenseSearch
