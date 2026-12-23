import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_3_0_0 : CutState := ⟨14,[9218,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_3_0_0 : frontier 4 5 f2436_state_r6_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_0 : cutEval 4 f2436_state_r6_0_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_0_0]
  rfl
def f2436_state_r6_0_3_0_1 : CutState := ⟨14,[9220,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_3_0_1 : frontier 4 5 f2436_state_r6_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_1 : cutEval 4 f2436_state_r6_0_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_0_1]
  rfl
def f2436_state_r6_0_3_0_2_0 : CutState := ⟨13,[6146,9224,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[146,274,1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_3_0_2_0 : frontier 4 6 f2436_state_r6_0_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_2_0 : cutEval 4 f2436_state_r6_0_3_0_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r6_0_3_0_2_0]
  rfl
def f2436_state_r6_0_3_0_2_1 : CutState := ⟨13,[6148,9224,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,524]),(false,[148,276,1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_3_0_2_1 : frontier 4 5 f2436_state_r6_0_3_0_2_1 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_2_1 : cutEval 4 f2436_state_r6_0_3_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_3_0_2_1]
  rfl
def f2436_state_r6_0_3_0_2_2 : CutState := ⟨13,[6152,9224,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,268,524]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r6_0_3_0_2_2 : frontier 4 2 f2436_state_r6_0_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_2_2 : cutEval 4 f2436_state_r6_0_3_0_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_3_0_2_2]
  rfl
def f2436_state_r6_0_3_0_2_3 : CutState := ⟨13,[9224,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_0_2_3 : frontier 4 1 f2436_state_r6_0_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_2_3 : cutEval 4 f2436_state_r6_0_3_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_0_2_3]
  rfl
def f2436_state_r6_0_3_0_2 : CutState := ⟨14,[9224,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_0_2 : frontier 4 1 f2436_state_r6_0_3_0_2 = [f2436_state_r6_0_3_0_2_0, f2436_state_r6_0_3_0_2_1, f2436_state_r6_0_3_0_2_2, f2436_state_r6_0_3_0_2_3] := by decide +kernel
theorem f2436_done_r6_0_3_0_2 : cutEval 4 f2436_state_r6_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_0_2]
  simp [f2436_done_r6_0_3_0_2_0, f2436_done_r6_0_3_0_2_1, f2436_done_r6_0_3_0_2_2, f2436_done_r6_0_3_0_2_3]
def f2436_state_r6_0_3_0_3 : CutState := ⟨14,[9232,8705,2576,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10248,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,4114]),(false,[546]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116]),(false,[548]),(false,[8260]),(false,[208,336,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_0_3_0_3 : frontier 4 1 f2436_state_r6_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r6_0_3_0_3 : cutEval 4 f2436_state_r6_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_3_0_3]
  rfl
end ShanDenseSearch
