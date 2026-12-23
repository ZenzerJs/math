import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_2_1_1_0 : CutState := ⟨13,[9217,8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_1_1_0 : frontier 4 1 f2436_state_r8_0_2_1_1_0 = [f2436_state_r8_0_2_1_1_0_0, f2436_state_r8_0_2_1_1_0_1, f2436_state_r8_0_2_1_1_0_2, f2436_state_r8_0_2_1_1_0_3] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_0 : cutEval 4 f2436_state_r8_0_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_1_1_0]
  simp [f2436_done_r8_0_2_1_1_0_0, f2436_done_r8_0_2_1_1_0_1, f2436_done_r8_0_2_1_1_0_2, f2436_done_r8_0_2_1_1_0_3]
def f2436_state_r8_0_2_1_1_1 : CutState := ⟨13,[9218,8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[]),(false,[]),(false,[]),(false,[140,268,1036,4108]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_1_1_1 : frontier 4 1 f2436_state_r8_0_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_1 : cutEval 4 f2436_state_r8_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_1_1_1]
  rfl
def f2436_state_r8_0_2_1_1_2 : CutState := ⟨13,[9224,8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,4108]),(false,[1044,2068,4116]),(false,[1060,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_1_1_2 : frontier 4 4 f2436_state_r8_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_2 : cutEval 4 f2436_state_r8_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_1_1_2]
  rfl
def f2436_state_r8_0_2_1_1_3 : CutState := ⟨13,[9232,8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[268,1036,4108]),(false,[148,2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_1_1_3 : frontier 4 4 f2436_state_r8_0_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_3 : cutEval 4 f2436_state_r8_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_1_1_3]
  rfl
def f2436_state_r8_0_2_1_1_4 : CutState := ⟨13,[9248,8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[268,1036,4108]),(false,[1044]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_1_1_4 : frontier 4 4 f2436_state_r8_0_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_4 : cutEval 4 f2436_state_r8_0_2_1_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_1_1_4]
  rfl
def f2436_state_r8_0_2_1_1_5 : CutState := ⟨13,[8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_1_1_5 : frontier 4 1 f2436_state_r8_0_2_1_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_1_5 : cutEval 4 f2436_state_r8_0_2_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_1_1_5]
  rfl
def f2436_state_r8_0_2_1_1 : CutState := ⟨14,[8708,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_1_1 : frontier 4 1 f2436_state_r8_0_2_1_1 = [f2436_state_r8_0_2_1_1_0, f2436_state_r8_0_2_1_1_1, f2436_state_r8_0_2_1_1_2, f2436_state_r8_0_2_1_1_3, f2436_state_r8_0_2_1_1_4, f2436_state_r8_0_2_1_1_5] := by decide +kernel
theorem f2436_done_r8_0_2_1_1 : cutEval 4 f2436_state_r8_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_1_1]
  simp [f2436_done_r8_0_2_1_1_0, f2436_done_r8_0_2_1_1_1, f2436_done_r8_0_2_1_1_2, f2436_done_r8_0_2_1_1_3, f2436_done_r8_0_2_1_1_4, f2436_done_r8_0_2_1_1_5]
def f2436_state_r8_0_2_1_2_0 : CutState := ⟨13,[9217,8720,4610,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[]),(false,[2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_1_2_0 : frontier 4 5 f2436_state_r8_0_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_2_1_2_0 : cutEval 4 f2436_state_r8_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_1_2_0]
  rfl
end ShanDenseSearch
