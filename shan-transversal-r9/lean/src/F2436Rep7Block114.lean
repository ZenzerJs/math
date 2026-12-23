import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block113
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_4_2_2 : CutState := ⟨14,[8708,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_1_4_2_2 : frontier 4 1 f2436_state_r7_1_4_2_2 = [f2436_state_r7_1_4_2_2_0, f2436_state_r7_1_4_2_2_1, f2436_state_r7_1_4_2_2_2, f2436_state_r7_1_4_2_2_3, f2436_state_r7_1_4_2_2_4] := by decide +kernel
theorem f2436_done_r7_1_4_2_2 : cutEval 4 f2436_state_r7_1_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_2]
  simp [f2436_done_r7_1_4_2_2_0, f2436_done_r7_1_4_2_2_1, f2436_done_r7_1_4_2_2_2, f2436_done_r7_1_4_2_2_3, f2436_done_r7_1_4_2_2_4]
def f2436_state_r7_1_4_2_3_0 : CutState := ⟨13,[9217,8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(false,[145,273,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[324,8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_2_3_0 : frontier 4 5 f2436_state_r7_1_4_2_3_0 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_3_0 : cutEval 4 f2436_state_r7_1_4_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_4_2_3_0]
  rfl
def f2436_state_r7_1_4_2_3_1 : CutState := ⟨13,[9218,8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[146]),(false,[546]),(false,[194,578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[]),(false,[196,324,8260]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_2_3_1 : frontier 4 1 f2436_state_r7_1_4_2_3_1 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_3_1 : cutEval 4 f2436_state_r7_1_4_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_3_1]
  rfl
def f2436_state_r7_1_4_2_3_2 : CutState := ⟨13,[9220,8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,8258]),(false,[140,268,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_2_3_2 : frontier 4 2 f2436_state_r7_1_4_2_3_2 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_3_2 : cutEval 4 f2436_state_r7_1_4_2_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_1_4_2_3_2]
  rfl
def f2436_state_r7_1_4_2_3_3 : CutState := ⟨13,[9224,8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,4108]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_1_4_2_3_3 : frontier 4 1 f2436_state_r7_1_4_2_3_3 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_3_3 : cutEval 4 f2436_state_r7_1_4_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_3_3]
  rfl
def f2436_state_r7_1_4_2_3_4 : CutState := ⟨13,[8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608])],2,11⟩
theorem f2436_children_r7_1_4_2_3_4 : frontier 4 1 f2436_state_r7_1_4_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_3_4 : cutEval 4 f2436_state_r7_1_4_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_3_4]
  rfl
def f2436_state_r7_1_4_2_3 : CutState := ⟨14,[8720,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6145,6148,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608])],2,11⟩
theorem f2436_children_r7_1_4_2_3 : frontier 4 1 f2436_state_r7_1_4_2_3 = [f2436_state_r7_1_4_2_3_0, f2436_state_r7_1_4_2_3_1, f2436_state_r7_1_4_2_3_2, f2436_state_r7_1_4_2_3_3, f2436_state_r7_1_4_2_3_4] := by decide +kernel
theorem f2436_done_r7_1_4_2_3 : cutEval 4 f2436_state_r7_1_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_3]
  simp [f2436_done_r7_1_4_2_3_0, f2436_done_r7_1_4_2_3_1, f2436_done_r7_1_4_2_3_2, f2436_done_r7_1_4_2_3_3, f2436_done_r7_1_4_2_3_4]
def f2436_state_r7_1_4_2_4 : CutState := ⟨14,[2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r7_1_4_2_4 : frontier 4 1 f2436_state_r7_1_4_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_4_2_4 : cutEval 4 f2436_state_r7_1_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_4_2_4]
  rfl
end ShanDenseSearch
