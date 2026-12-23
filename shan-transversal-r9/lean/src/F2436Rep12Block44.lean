import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block43
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_0_2_1_0_2_2 : CutState := ⟨11,[10272,6145,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[276,2068,8212]),(false,[4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,4192])],0,11⟩
theorem f2436_children_r12_1_0_2_1_0_2_2 : frontier 4 3 f2436_state_r12_1_0_2_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_0_2_2 : cutEval 4 f2436_state_r12_1_0_2_1_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_0_2_1_0_2_2]
  rfl
def f2436_state_r12_1_0_2_1_0_2 : CutState := ⟨12,[10272,6145,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[276,2068,8212]),(false,[4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,4192])],0,11⟩
theorem f2436_children_r12_1_0_2_1_0_2 : frontier 4 1 f2436_state_r12_1_0_2_1_0_2 = [f2436_state_r12_1_0_2_1_0_2_0, f2436_state_r12_1_0_2_1_0_2_1, f2436_state_r12_1_0_2_1_0_2_2] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_0_2 : cutEval 4 f2436_state_r12_1_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1_0_2]
  simp [f2436_done_r12_1_0_2_1_0_2_0, f2436_done_r12_1_0_2_1_0_2_1, f2436_done_r12_1_0_2_1_0_2_2]
def f2436_state_r12_1_0_2_1_0_3 : CutState := ⟨12,[6145,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r12_1_0_2_1_0_3 : frontier 4 1 f2436_state_r12_1_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_0_3 : cutEval 4 f2436_state_r12_1_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1_0_3]
  rfl
def f2436_state_r12_1_0_2_1_0 : CutState := ⟨13,[6145,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041]),(false,[161,545,1057]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r12_1_0_2_1_0 : frontier 4 1 f2436_state_r12_1_0_2_1_0 = [f2436_state_r12_1_0_2_1_0_0, f2436_state_r12_1_0_2_1_0_1, f2436_state_r12_1_0_2_1_0_2, f2436_state_r12_1_0_2_1_0_3] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_0 : cutEval 4 f2436_state_r12_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1_0]
  simp [f2436_done_r12_1_0_2_1_0_0, f2436_done_r12_1_0_2_1_0_1, f2436_done_r12_1_0_2_1_0_2, f2436_done_r12_1_0_2_1_0_3]
def f2436_state_r12_1_0_2_1_1 : CutState := ⟨13,[6148,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146]),(false,[162,546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,8212]),(false,[]),(false,[196,324,8260]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r12_1_0_2_1_1 : frontier 4 1 f2436_state_r12_1_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_1 : cutEval 4 f2436_state_r12_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1_1]
  rfl
def f2436_state_r12_1_0_2_1_2 : CutState := ⟨13,[6176,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,2065]),(false,[161,545,1057]),(false,[138,1034,4106,8202]),(false,[146]),(false,[162,546,1058]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r12_1_0_2_1_2 : frontier 4 2 f2436_state_r12_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_2 : cutEval 4 f2436_state_r12_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_0_2_1_2]
  rfl
def f2436_state_r12_1_0_2_1_3 : CutState := ⟨13,[4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r12_1_0_2_1_3 : frontier 4 1 f2436_state_r12_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r12_1_0_2_1_3 : cutEval 4 f2436_state_r12_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1_3]
  rfl
def f2436_state_r12_1_0_2_1 : CutState := ⟨14,[4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6176]),(true,[10244,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r12_1_0_2_1 : frontier 4 1 f2436_state_r12_1_0_2_1 = [f2436_state_r12_1_0_2_1_0, f2436_state_r12_1_0_2_1_1, f2436_state_r12_1_0_2_1_2, f2436_state_r12_1_0_2_1_3] := by decide +kernel
theorem f2436_done_r12_1_0_2_1 : cutEval 4 f2436_state_r12_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_0_2_1]
  simp [f2436_done_r12_1_0_2_1_0, f2436_done_r12_1_0_2_1_1, f2436_done_r12_1_0_2_1_2, f2436_done_r12_1_0_2_1_3]
end ShanDenseSearch
