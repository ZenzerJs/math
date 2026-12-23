import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block18
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_3_0_2 : CutState := ⟨13,[9217,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_0_2 : frontier 4 1 f2436_state_r6_0_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_0_2 : cutEval 4 f2436_state_r6_0_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3_0_2]
  rfl
def f2436_state_r6_0_2_3_0 : CutState := ⟨14,[9217,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_0 : frontier 4 1 f2436_state_r6_0_2_3_0 = [f2436_state_r6_0_2_3_0_0, f2436_state_r6_0_2_3_0_1, f2436_state_r6_0_2_3_0_2] := by decide +kernel
theorem f2436_done_r6_0_2_3_0 : cutEval 4 f2436_state_r6_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3_0]
  simp [f2436_done_r6_0_2_3_0_0, f2436_done_r6_0_2_3_0_1, f2436_done_r6_0_2_3_0_2]
def f2436_state_r6_0_2_3_1 : CutState := ⟨14,[9218,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548,1060,8228]),(false,[324,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_1 : frontier 4 3 f2436_state_r6_0_2_3_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_1 : cutEval 4 f2436_state_r6_0_2_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_3_1]
  rfl
def f2436_state_r6_0_2_3_2 : CutState := ⟨14,[9220,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546,1058,8226]),(false,[322,8258]),(false,[140,268,4108]),(false,[148,276,2068,4116]),(false,[548]),(false,[196,324,2116,4164]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_2 : frontier 4 3 f2436_state_r6_0_2_3_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_2 : cutEval 4 f2436_state_r6_0_2_3_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_3_2]
  rfl
def f2436_state_r6_0_2_3_3_0 : CutState := ⟨13,[6146,9224,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[546,1058,8226]),(false,[194,322,8258]),(false,[140,268,4108]),(false,[148,276,2068,4116]),(false,[548]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_3_3_0 : frontier 4 5 f2436_state_r6_0_2_3_3_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_3_0 : cutEval 4 f2436_state_r6_0_2_3_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_3_3_0]
  rfl
def f2436_state_r6_0_2_3_3_1 : CutState := ⟨13,[6148,9224,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[548,1060,8228]),(false,[196,324,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_3_3_1 : frontier 4 5 f2436_state_r6_0_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_3_1 : cutEval 4 f2436_state_r6_0_2_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_3_3_1]
  rfl
def f2436_state_r6_0_2_3_3_2 : CutState := ⟨13,[9224,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_3_2 : frontier 4 1 f2436_state_r6_0_2_3_3_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_3_3_2 : cutEval 4 f2436_state_r6_0_2_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3_3_2]
  rfl
def f2436_state_r6_0_2_3_3 : CutState := ⟨14,[9224,8720,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_2_3_3 : frontier 4 1 f2436_state_r6_0_2_3_3 = [f2436_state_r6_0_2_3_3_0, f2436_state_r6_0_2_3_3_1, f2436_state_r6_0_2_3_3_2] := by decide +kernel
theorem f2436_done_r6_0_2_3_3 : cutEval 4 f2436_state_r6_0_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_3_3]
  simp [f2436_done_r6_0_2_3_3_0, f2436_done_r6_0_2_3_3_1, f2436_done_r6_0_2_3_3_2]
end ShanDenseSearch
