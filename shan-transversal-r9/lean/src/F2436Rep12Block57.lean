import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block56
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_2_3_0_1 : CutState := ⟨13,[6152,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_2_3_0_1 : frontier 4 1 f2436_state_r12_1_2_3_0_1 = [f2436_state_r12_1_2_3_0_1_0, f2436_state_r12_1_2_3_0_1_1, f2436_state_r12_1_2_3_0_1_2, f2436_state_r12_1_2_3_0_1_3] := by decide +kernel
theorem f2436_done_r12_1_2_3_0_1 : cutEval 4 f2436_state_r12_1_2_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_3_0_1]
  simp [f2436_done_r12_1_2_3_0_1_0, f2436_done_r12_1_2_3_0_1_1, f2436_done_r12_1_2_3_0_1_2, f2436_done_r12_1_2_3_0_1_3]
def f2436_state_r12_1_2_3_0_2 : CutState := ⟨13,[6176,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,273,1041,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[2116,4164]),(false,[336]),(false,[])],1,11⟩
theorem f2436_children_r12_1_2_3_0_2 : frontier 4 1 f2436_state_r12_1_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_0_2 : cutEval 4 f2436_state_r12_1_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_3_0_2]
  rfl
def f2436_state_r12_1_2_3_0_3 : CutState := ⟨13,[4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r12_1_2_3_0_3 : frontier 4 1 f2436_state_r12_1_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_0_3 : cutEval 4 f2436_state_r12_1_2_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_3_0_3]
  rfl
def f2436_state_r12_1_2_3_0 : CutState := ⟨14,[4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r12_1_2_3_0 : frontier 4 1 f2436_state_r12_1_2_3_0 = [f2436_state_r12_1_2_3_0_0, f2436_state_r12_1_2_3_0_1, f2436_state_r12_1_2_3_0_2, f2436_state_r12_1_2_3_0_3] := by decide +kernel
theorem f2436_done_r12_1_2_3_0 : cutEval 4 f2436_state_r12_1_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_3_0]
  simp [f2436_done_r12_1_2_3_0_0, f2436_done_r12_1_2_3_0_1, f2436_done_r12_1_2_3_0_2, f2436_done_r12_1_2_3_0_3]
def f2436_state_r12_1_2_3_1_0 : CutState := ⟨13,[6145,4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_2_3_1_0 : frontier 4 2 f2436_state_r12_1_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_1_0 : cutEval 4 f2436_state_r12_1_2_3_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r12_1_2_3_1_0]
  rfl
def f2436_state_r12_1_2_3_1_1 : CutState := ⟨13,[6148,4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146]),(false,[]),(false,[194]),(false,[140,524,1036]),(false,[148]),(false,[]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r12_1_2_3_1_1 : frontier 4 1 f2436_state_r12_1_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_1_1 : cutEval 4 f2436_state_r12_1_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_3_1_1]
  rfl
def f2436_state_r12_1_2_3_1_2_0 : CutState := ⟨12,[10241,6152,4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[]),(false,[8258]),(false,[140,524,1036]),(false,[148,4116]),(false,[2084,4132]),(false,[2116]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_1_2_3_1_2_0 : frontier 4 5 f2436_state_r12_1_2_3_1_2_0 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_1_2_0 : cutEval 4 f2436_state_r12_1_2_3_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_1_2_3_1_2_0]
  rfl
def f2436_state_r12_1_2_3_1_2_1 : CutState := ⟨12,[10244,6152,4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[8210]),(false,[]),(false,[8258]),(false,[140,524,1036]),(false,[148,4116]),(false,[4132]),(false,[196,4164]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_1_2_3_1_2_1 : frontier 4 3 f2436_state_r12_1_2_3_1_2_1 = [] := by decide +kernel
theorem f2436_done_r12_1_2_3_1_2_1 : cutEval 4 f2436_state_r12_1_2_3_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_3_1_2_1]
  rfl
end ShanDenseSearch
