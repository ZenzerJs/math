import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block86
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_3_3_0_3 : CutState := ⟨12,[9217,8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[324,8260]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_3_0_3 : frontier 4 1 f2436_state_r7_1_2_3_3_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_0_3 : cutEval 4 f2436_state_r7_1_2_3_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_0_3]
  rfl
def f2436_state_r7_1_2_3_3_0 : CutState := ⟨13,[9217,8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6176]),(false,[145,273,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[324,8260]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_3_0 : frontier 4 1 f2436_state_r7_1_2_3_3_0 = [f2436_state_r7_1_2_3_3_0_0, f2436_state_r7_1_2_3_3_0_1, f2436_state_r7_1_2_3_3_0_2, f2436_state_r7_1_2_3_3_0_3] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_0 : cutEval 4 f2436_state_r7_1_2_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_0]
  simp [f2436_done_r7_1_2_3_3_0_0, f2436_done_r7_1_2_3_3_0_1, f2436_done_r7_1_2_3_3_0_2, f2436_done_r7_1_2_3_3_0_3]
def f2436_state_r7_1_2_3_3_1 : CutState := ⟨13,[9218,8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,4106]),(false,[]),(false,[4130]),(false,[194,578,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[]),(false,[196,324,8260]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_3_1 : frontier 4 1 f2436_state_r7_1_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_1 : cutEval 4 f2436_state_r7_1_2_3_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_1]
  rfl
def f2436_state_r7_1_2_3_3_2 : CutState := ⟨13,[9220,8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[]),(false,[194,578,1090,8258]),(false,[140,524,2060,4108]),(false,[]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_3_2 : frontier 4 1 f2436_state_r7_1_2_3_3_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_2 : cutEval 4 f2436_state_r7_1_2_3_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_2]
  rfl
def f2436_state_r7_1_2_3_3_3 : CutState := ⟨13,[9232,8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,273,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[])],1,11⟩
theorem f2436_children_r7_1_2_3_3_3 : frontier 4 1 f2436_state_r7_1_2_3_3_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_3 : cutEval 4 f2436_state_r7_1_2_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_3]
  rfl
def f2436_state_r7_1_2_3_3_4 : CutState := ⟨13,[8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r7_1_2_3_3_4 : frontier 4 1 f2436_state_r7_1_2_3_3_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_3_4 : cutEval 4 f2436_state_r7_1_2_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3_4]
  rfl
def f2436_state_r7_1_2_3_3 : CutState := ⟨14,[8736,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6145,6148,6152,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r7_1_2_3_3 : frontier 4 1 f2436_state_r7_1_2_3_3 = [f2436_state_r7_1_2_3_3_0, f2436_state_r7_1_2_3_3_1, f2436_state_r7_1_2_3_3_2, f2436_state_r7_1_2_3_3_3, f2436_state_r7_1_2_3_3_4] := by decide +kernel
theorem f2436_done_r7_1_2_3_3 : cutEval 4 f2436_state_r7_1_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_3]
  simp [f2436_done_r7_1_2_3_3_0, f2436_done_r7_1_2_3_3_1, f2436_done_r7_1_2_3_3_2, f2436_done_r7_1_2_3_3_3, f2436_done_r7_1_2_3_3_4]
def f2436_state_r7_1_2_3_4 : CutState := ⟨14,[2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,11⟩
theorem f2436_children_r7_1_2_3_4 : frontier 4 1 f2436_state_r7_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_4 : cutEval 4 f2436_state_r7_1_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_4]
  rfl
end ShanDenseSearch
