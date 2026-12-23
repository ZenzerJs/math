import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block30
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_2_4_2_3 : CutState := ⟨13,[9248,8708,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r5_0_2_4_2_3 : frontier 4 1 f2436_state_r5_0_2_4_2_3 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_2_3 : cutEval 4 f2436_state_r5_0_2_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_2_3]
  rfl
def f2436_state_r5_0_2_4_2_4 : CutState := ⟨13,[8708,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r5_0_2_4_2_4 : frontier 4 1 f2436_state_r5_0_2_4_2_4 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_2_4 : cutEval 4 f2436_state_r5_0_2_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_2_4]
  rfl
def f2436_state_r5_0_2_4_2 : CutState := ⟨14,[8708,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r5_0_2_4_2 : frontier 4 1 f2436_state_r5_0_2_4_2 = [f2436_state_r5_0_2_4_2_0, f2436_state_r5_0_2_4_2_1, f2436_state_r5_0_2_4_2_2, f2436_state_r5_0_2_4_2_3, f2436_state_r5_0_2_4_2_4] := by decide +kernel
theorem f2436_done_r5_0_2_4_2 : cutEval 4 f2436_state_r5_0_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_2]
  simp [f2436_done_r5_0_2_4_2_0, f2436_done_r5_0_2_4_2_1, f2436_done_r5_0_2_4_2_2, f2436_done_r5_0_2_4_2_3, f2436_done_r5_0_2_4_2_4]
def f2436_state_r5_0_2_4_3_0_0 : CutState := ⟨12,[10242,9217,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[8228]),(false,[324,8260]),(false,[2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r5_0_2_4_3_0_0 : frontier 4 4 f2436_state_r5_0_2_4_3_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_3_0_0 : cutEval 4 f2436_state_r5_0_2_4_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_2_4_3_0_0]
  rfl
def f2436_state_r5_0_2_4_3_0_1 : CutState := ⟨12,[10244,9217,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[4116]),(false,[1060]),(false,[196,324]),(false,[2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r5_0_2_4_3_0_1 : frontier 4 4 f2436_state_r5_0_2_4_3_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_3_0_1 : cutEval 4 f2436_state_r5_0_2_4_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_0_2_4_3_0_1]
  rfl
def f2436_state_r5_0_2_4_3_0_2 : CutState := ⟨12,[9217,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r5_0_2_4_3_0_2 : frontier 4 1 f2436_state_r5_0_2_4_3_0_2 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_3_0_2 : cutEval 4 f2436_state_r5_0_2_4_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_3_0_2]
  rfl
def f2436_state_r5_0_2_4_3_0 : CutState := ⟨13,[9217,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r5_0_2_4_3_0 : frontier 4 1 f2436_state_r5_0_2_4_3_0 = [f2436_state_r5_0_2_4_3_0_0, f2436_state_r5_0_2_4_3_0_1, f2436_state_r5_0_2_4_3_0_2] := by decide +kernel
theorem f2436_done_r5_0_2_4_3_0 : cutEval 4 f2436_state_r5_0_2_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_3_0]
  simp [f2436_done_r5_0_2_4_3_0_0, f2436_done_r5_0_2_4_3_0_1, f2436_done_r5_0_2_4_3_0_2]
def f2436_state_r5_0_2_4_3_1 : CutState := ⟨13,[9218,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[2066,4114]),(false,[]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[1060,8228]),(false,[324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r5_0_2_4_3_1 : frontier 4 1 f2436_state_r5_0_2_4_3_1 = [] := by decide +kernel
theorem f2436_done_r5_0_2_4_3_1 : cutEval 4 f2436_state_r5_0_2_4_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_2_4_3_1]
  rfl
end ShanDenseSearch
