import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block33
import F2436Rep0Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_1_0_2 : CutState := ⟨13,[6176,9217,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_0_3_1_0_2 : frontier 4 1 f2436_state_r0_0_3_1_0_2 = [f2436_state_r0_0_3_1_0_2_0, f2436_state_r0_0_3_1_0_2_1, f2436_state_r0_0_3_1_0_2_2] := by decide +kernel
theorem f2436_done_r0_0_3_1_0_2 : cutEval 4 f2436_state_r0_0_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1_0_2]
  simp [f2436_done_r0_0_3_1_0_2_0, f2436_done_r0_0_3_1_0_2_1, f2436_done_r0_0_3_1_0_2_2]
def f2436_state_r0_0_3_1_0_3 : CutState := ⟨13,[9217,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_3_1_0_3 : frontier 4 1 f2436_state_r0_0_3_1_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_1_0_3 : cutEval 4 f2436_state_r0_0_3_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1_0_3]
  rfl
def f2436_state_r0_0_3_1_0 : CutState := ⟨14,[9217,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_3_1_0 : frontier 4 1 f2436_state_r0_0_3_1_0 = [f2436_state_r0_0_3_1_0_0, f2436_state_r0_0_3_1_0_1, f2436_state_r0_0_3_1_0_2, f2436_state_r0_0_3_1_0_3] := by decide +kernel
theorem f2436_done_r0_0_3_1_0 : cutEval 4 f2436_state_r0_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1_0]
  simp [f2436_done_r0_0_3_1_0_0, f2436_done_r0_0_3_1_0_1, f2436_done_r0_0_3_1_0_2, f2436_done_r0_0_3_1_0_3]
def f2436_state_r0_0_3_1_1 : CutState := ⟨14,[9220,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,290,1058]),(false,[322]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_3_1_1 : frontier 4 1 f2436_state_r0_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_1_1 : cutEval 4 f2436_state_r0_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1_1]
  rfl
def f2436_state_r0_0_3_1_2 : CutState := ⟨14,[9224,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_0_3_1_2 : frontier 4 4 f2436_state_r0_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_1_2 : cutEval 4 f2436_state_r0_0_3_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_1_2]
  rfl
def f2436_state_r0_0_3_1_3 : CutState := ⟨14,[9248,8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10248]),(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[162,290,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[]),(false,[8260]),(false,[208,592,1104]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_0_3_1_3 : frontier 4 2 f2436_state_r0_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_1_3 : cutEval 4 f2436_state_r0_0_3_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_3_1_3]
  rfl
def f2436_state_r0_0_3_1_4 : CutState := ⟨14,[8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_3_1_4 : frontier 4 1 f2436_state_r0_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r0_0_3_1_4 : cutEval 4 f2436_state_r0_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1_4]
  rfl
def f2436_state_r0_0_3_1 : CutState := ⟨15,[8706,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_3_1 : frontier 4 1 f2436_state_r0_0_3_1 = [f2436_state_r0_0_3_1_0, f2436_state_r0_0_3_1_1, f2436_state_r0_0_3_1_2, f2436_state_r0_0_3_1_3, f2436_state_r0_0_3_1_4] := by decide +kernel
theorem f2436_done_r0_0_3_1 : cutEval 4 f2436_state_r0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_1]
  simp [f2436_done_r0_0_3_1_0, f2436_done_r0_0_3_1_1, f2436_done_r0_0_3_1_2, f2436_done_r0_0_3_1_3, f2436_done_r0_0_3_1_4]
end ShanDenseSearch
