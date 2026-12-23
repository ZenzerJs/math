import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_2_1_0_0 : CutState := ⟨13,[6160,9217,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548]),(false,[8260]),(false,[592]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_0_2_1_0_0 : frontier 4 5 f2436_state_r6_0_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_0_0 : cutEval 4 f2436_state_r6_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_1_0_0]
  rfl
def f2436_state_r6_0_2_1_0_1 : CutState := ⟨13,[6176,9217,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,4106]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_1_0_1 : frontier 4 5 f2436_state_r6_0_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_0_1 : cutEval 4 f2436_state_r6_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r6_0_2_1_0_1]
  rfl
def f2436_state_r6_0_2_1_0_2 : CutState := ⟨13,[9217,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_1_0_2 : frontier 4 1 f2436_state_r6_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_0_2 : cutEval 4 f2436_state_r6_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_0_2]
  rfl
def f2436_state_r6_0_2_1_0 : CutState := ⟨14,[9217,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_1_0 : frontier 4 1 f2436_state_r6_0_2_1_0 = [f2436_state_r6_0_2_1_0_0, f2436_state_r6_0_2_1_0_1, f2436_state_r6_0_2_1_0_2] := by decide +kernel
theorem f2436_done_r6_0_2_1_0 : cutEval 4 f2436_state_r6_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_2_1_0]
  simp [f2436_done_r6_0_2_1_0_0, f2436_done_r6_0_2_1_0_1, f2436_done_r6_0_2_1_0_2]
def f2436_state_r6_0_2_1_1 : CutState := ⟨14,[9220,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[322]),(false,[140,268,4108]),(false,[532]),(false,[548]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_0_2_1_1 : frontier 4 3 f2436_state_r6_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_1 : cutEval 4 f2436_state_r6_0_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_0_2_1_1]
  rfl
def f2436_state_r6_0_2_1_2_0 : CutState := ⟨13,[6146,9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,4108]),(false,[532]),(false,[548]),(false,[]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r6_0_2_1_2_0 : frontier 4 4 f2436_state_r6_0_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_0 : cutEval 4 f2436_state_r6_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_2_1_2_0]
  rfl
def f2436_state_r6_0_2_1_2_1_0 : CutState := ⟨12,[10256,6148,9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,4114]),(false,[290,2082]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[592]),(false,[])],0,11⟩
theorem f2436_children_r6_0_2_1_2_1_0 : frontier 4 4 f2436_state_r6_0_2_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_1_0 : cutEval 4 f2436_state_r6_0_2_1_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_2_1_2_1_0]
  rfl
def f2436_state_r6_0_2_1_2_1_1 : CutState := ⟨12,[10272,6148,9224,8706,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[274,2066]),(false,[162,290,4130]),(false,[194,322,2114,4162]),(false,[140,268]),(false,[8212]),(false,[548,1060]),(false,[8260]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r6_0_2_1_2_1_1 : frontier 4 4 f2436_state_r6_0_2_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r6_0_2_1_2_1_1 : cutEval 4 f2436_state_r6_0_2_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_0_2_1_2_1_1]
  rfl
end ShanDenseSearch
