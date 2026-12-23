import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_1_1 : CutState := ⟨15,[8706,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_0_1_1 : frontier 4 1 f2436_state_r6_0_1_1 = [f2436_state_r6_0_1_1_0, f2436_state_r6_0_1_1_1, f2436_state_r6_0_1_1_2, f2436_state_r6_0_1_1_3, f2436_state_r6_0_1_1_4, f2436_state_r6_0_1_1_5] := by decide +kernel
theorem f2436_done_r6_0_1_1 : cutEval 4 f2436_state_r6_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_1]
  simp [f2436_done_r6_0_1_1_0, f2436_done_r6_0_1_1_1, f2436_done_r6_0_1_1_2, f2436_done_r6_0_1_1_3, f2436_done_r6_0_1_1_4, f2436_done_r6_0_1_1_5]
def f2436_state_r6_0_1_2_0 : CutState := ⟨14,[9217,8712,2564,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_1_2_0 : frontier 4 5 f2436_state_r6_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_0 : cutEval 4 f2436_state_r6_0_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_1_2_0]
  rfl
def f2436_state_r6_0_1_2_1_0 : CutState := ⟨13,[6146,9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,292]),(false,[324]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r6_0_1_2_1_0 : frontier 4 2 f2436_state_r6_0_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_0 : cutEval 4 f2436_state_r6_0_1_2_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_0_1_2_1_0]
  rfl
def f2436_state_r6_0_1_2_1_1_0 : CutState := ⟨12,[10256,6152,9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[292,8228]),(false,[324,8260]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r6_0_1_2_1_1_0 : frontier 4 3 f2436_state_r6_0_1_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_1_0 : cutEval 4 f2436_state_r6_0_1_2_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_1_2_1_1_0]
  rfl
def f2436_state_r6_0_1_2_1_1_1 : CutState := ⟨12,[10272,6152,9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[140,268,1036]),(false,[276,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r6_0_1_2_1_1_1 : frontier 4 3 f2436_state_r6_0_1_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_1_1 : cutEval 4 f2436_state_r6_0_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_1_2_1_1_1]
  rfl
def f2436_state_r6_0_1_2_1_1_2 : CutState := ⟨12,[6152,9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_1_2_1_1_2 : frontier 4 1 f2436_state_r6_0_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_1_2 : cutEval 4 f2436_state_r6_0_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_2_1_1_2]
  rfl
def f2436_state_r6_0_1_2_1_1 : CutState := ⟨13,[6152,9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_1_2_1_1 : frontier 4 1 f2436_state_r6_0_1_2_1_1 = [f2436_state_r6_0_1_2_1_1_0, f2436_state_r6_0_1_2_1_1_1, f2436_state_r6_0_1_2_1_1_2] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_1 : cutEval 4 f2436_state_r6_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_2_1_1]
  simp [f2436_done_r6_0_1_2_1_1_0, f2436_done_r6_0_1_2_1_1_1, f2436_done_r6_0_1_2_1_1_2]
def f2436_state_r6_0_1_2_1_2 : CutState := ⟨13,[9218,8712,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r6_0_1_2_1_2 : frontier 4 1 f2436_state_r6_0_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r6_0_1_2_1_2 : cutEval 4 f2436_state_r6_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_1_2_1_2]
  rfl
end ShanDenseSearch
