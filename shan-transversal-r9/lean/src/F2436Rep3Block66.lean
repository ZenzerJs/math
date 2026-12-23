import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block65
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_2_1_2_1 : CutState := ⟨12,[10272,6152,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,545,1057,4129]),(false,[138,522,1034,8202]),(false,[8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276,2068]),(false,[4132]),(false,[196,324,2116]),(false,[336,2128]),(false,[224,608,4192])],0,11⟩
theorem f2436_children_r3_1_0_2_1_2_1 : frontier 4 1 f2436_state_r3_1_0_2_1_2_1 = [f2436_state_r3_1_0_2_1_2_1_0, f2436_state_r3_1_0_2_1_2_1_1, f2436_state_r3_1_0_2_1_2_1_2, f2436_state_r3_1_0_2_1_2_1_3] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_2_1 : cutEval 4 f2436_state_r3_1_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_2_1]
  simp [f2436_done_r3_1_0_2_1_2_1_0, f2436_done_r3_1_0_2_1_2_1_1, f2436_done_r3_1_0_2_1_2_1_2, f2436_done_r3_1_0_2_1_2_1_3]
def f2436_state_r3_1_0_2_1_2_2 : CutState := ⟨12,[6152,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_1_0_2_1_2_2 : frontier 4 1 f2436_state_r3_1_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_2_2 : cutEval 4 f2436_state_r3_1_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_2_2]
  rfl
def f2436_state_r3_1_0_2_1_2 : CutState := ⟨13,[6152,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_1_0_2_1_2 : frontier 4 1 f2436_state_r3_1_0_2_1_2 = [f2436_state_r3_1_0_2_1_2_0, f2436_state_r3_1_0_2_1_2_1, f2436_state_r3_1_0_2_1_2_2] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_2 : cutEval 4 f2436_state_r3_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_2]
  simp [f2436_done_r3_1_0_2_1_2_0, f2436_done_r3_1_0_2_1_2_1, f2436_done_r3_1_0_2_1_2_2]
def f2436_state_r3_1_0_2_1_3 : CutState := ⟨13,[6176,8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,2065]),(false,[161,545,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_1_0_2_1_3 : frontier 4 1 f2436_state_r3_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_3 : cutEval 4 f2436_state_r3_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_3]
  rfl
def f2436_state_r3_1_0_2_1_4 : CutState := ⟨13,[8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_0_2_1_4 : frontier 4 1 f2436_state_r3_1_0_2_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_1_4 : cutEval 4 f2436_state_r3_1_0_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1_4]
  rfl
def f2436_state_r3_1_0_2_1 : CutState := ⟨14,[8708,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_0_2_1 : frontier 4 1 f2436_state_r3_1_0_2_1 = [f2436_state_r3_1_0_2_1_0, f2436_state_r3_1_0_2_1_1, f2436_state_r3_1_0_2_1_2, f2436_state_r3_1_0_2_1_3, f2436_state_r3_1_0_2_1_4] := by decide +kernel
theorem f2436_done_r3_1_0_2_1 : cutEval 4 f2436_state_r3_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_1]
  simp [f2436_done_r3_1_0_2_1_0, f2436_done_r3_1_0_2_1_1, f2436_done_r3_1_0_2_1_2, f2436_done_r3_1_0_2_1_3, f2436_done_r3_1_0_2_1_4]
def f2436_state_r3_1_0_2_2_0_0 : CutState := ⟨12,[10244,6145,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[8210]),(false,[]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[4132]),(false,[196,324]),(false,[1104,8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r3_1_0_2_2_0_0 : frontier 4 1 f2436_state_r3_1_0_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_0_0 : cutEval 4 f2436_state_r3_1_0_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_0_0]
  rfl
def f2436_state_r3_1_0_2_2_0_1 : CutState := ⟨12,[10256,6145,8712,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106]),(false,[146,1042]),(false,[]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[2084]),(false,[196,324,2116]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r3_1_0_2_2_0_1 : frontier 4 1 f2436_state_r3_1_0_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_2_0_1 : cutEval 4 f2436_state_r3_1_0_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_2_0_1]
  rfl
end ShanDenseSearch
