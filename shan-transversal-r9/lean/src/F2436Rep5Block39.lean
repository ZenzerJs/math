import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_3_4_1_0 : CutState := ⟨13,[9217,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r5_0_3_4_1_0 : frontier 4 1 f2436_state_r5_0_3_4_1_0 = [f2436_state_r5_0_3_4_1_0_0, f2436_state_r5_0_3_4_1_0_1, f2436_state_r5_0_3_4_1_0_2] := by decide +kernel
theorem f2436_done_r5_0_3_4_1_0 : cutEval 4 f2436_state_r5_0_3_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_1_0]
  simp [f2436_done_r5_0_3_4_1_0_0, f2436_done_r5_0_3_4_1_0_1, f2436_done_r5_0_3_4_1_0_2]
def f2436_state_r5_0_3_4_1_1 : CutState := ⟨13,[9220,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[162,290,1058]),(false,[322]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r5_0_3_4_1_1 : frontier 4 1 f2436_state_r5_0_3_4_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_1_1 : cutEval 4 f2436_state_r5_0_3_4_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_1_1]
  rfl
def f2436_state_r5_0_3_4_1_2 : CutState := ⟨13,[9224,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r5_0_3_4_1_2 : frontier 4 5 f2436_state_r5_0_3_4_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_1_2 : cutEval 4 f2436_state_r5_0_3_4_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_3_4_1_2]
  rfl
def f2436_state_r5_0_3_4_1_3 : CutState := ⟨13,[9248,8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[162,290]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[8260]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r5_0_3_4_1_3 : frontier 4 1 f2436_state_r5_0_3_4_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_1_3 : cutEval 4 f2436_state_r5_0_3_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_1_3]
  rfl
def f2436_state_r5_0_3_4_1_4 : CutState := ⟨13,[8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r5_0_3_4_1_4 : frontier 4 1 f2436_state_r5_0_3_4_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_1_4 : cutEval 4 f2436_state_r5_0_3_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_1_4]
  rfl
def f2436_state_r5_0_3_4_1 : CutState := ⟨14,[8706,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r5_0_3_4_1 : frontier 4 1 f2436_state_r5_0_3_4_1 = [f2436_state_r5_0_3_4_1_0, f2436_state_r5_0_3_4_1_1, f2436_state_r5_0_3_4_1_2, f2436_state_r5_0_3_4_1_3, f2436_state_r5_0_3_4_1_4] := by decide +kernel
theorem f2436_done_r5_0_3_4_1 : cutEval 4 f2436_state_r5_0_3_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_3_4_1]
  simp [f2436_done_r5_0_3_4_1_0, f2436_done_r5_0_3_4_1_1, f2436_done_r5_0_3_4_1_2, f2436_done_r5_0_3_4_1_3, f2436_done_r5_0_3_4_1_4]
def f2436_state_r5_0_3_4_2_0_0 : CutState := ⟨12,[10242,9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,4106]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[292]),(false,[324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r5_0_3_4_2_0_0 : frontier 4 4 f2436_state_r5_0_3_4_2_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_2_0_0 : cutEval 4 f2436_state_r5_0_3_4_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_3_4_2_0_0]
  rfl
def f2436_state_r5_0_3_4_2_0_1 : CutState := ⟨12,[10248,9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r5_0_3_4_2_0_1 : frontier 4 4 f2436_state_r5_0_3_4_2_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_3_4_2_0_1 : cutEval 4 f2436_state_r5_0_3_4_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_3_4_2_0_1]
  rfl
end ShanDenseSearch
