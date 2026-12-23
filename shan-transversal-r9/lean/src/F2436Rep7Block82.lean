import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_3_0_2 : CutState := ⟨13,[9232,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,273,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[8260]),(false,[208,336]),(false,[])],1,11⟩
theorem f2436_children_r7_1_2_3_0_2 : frontier 4 1 f2436_state_r7_1_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_2 : cutEval 4 f2436_state_r7_1_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_0_2]
  rfl
def f2436_state_r7_1_2_3_0_3_0_0 : CutState := ⟨11,[145,6145,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546,4130]),(false,[578]),(false,[140,1036,2060]),(false,[276,8212]),(false,[2084,4132]),(false,[]),(false,[336,1104,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_0_3_0_0 : frontier 4 3 f2436_state_r7_1_2_3_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_0_0 : cutEval 4 f2436_state_r7_1_2_3_0_3_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_3_0_3_0_0]
  rfl
def f2436_state_r7_1_2_3_0_3_0_1 : CutState := ⟨11,[273,6145,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[578]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[]),(false,[208,1104,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_0_3_0_1 : frontier 4 4 f2436_state_r7_1_2_3_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_0_1 : cutEval 4 f2436_state_r7_1_2_3_0_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_3_0_3_0_1]
  rfl
def f2436_state_r7_1_2_3_0_3_0_2 : CutState := ⟨11,[1041,6145,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,8210]),(false,[546,4130]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_0_3_0_2 : frontier 4 4 f2436_state_r7_1_2_3_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_0_2 : cutEval 4 f2436_state_r7_1_2_3_0_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_3_0_3_0_2]
  rfl
def f2436_state_r7_1_2_3_0_3_0_3 : CutState := ⟨11,[6145,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[578]),(false,[140,524,1036,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_3_0_3_0_3 : frontier 4 1 f2436_state_r7_1_2_3_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_0_3 : cutEval 4 f2436_state_r7_1_2_3_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_0_3_0_3]
  rfl
def f2436_state_r7_1_2_3_0_3_0 : CutState := ⟨12,[6145,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[578]),(false,[140,524,1036,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_3_0_3_0 : frontier 4 1 f2436_state_r7_1_2_3_0_3_0 = [f2436_state_r7_1_2_3_0_3_0_0, f2436_state_r7_1_2_3_0_3_0_1, f2436_state_r7_1_2_3_0_3_0_2, f2436_state_r7_1_2_3_0_3_0_3] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_0 : cutEval 4 f2436_state_r7_1_2_3_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_0_3_0]
  simp [f2436_done_r7_1_2_3_0_3_0_0, f2436_done_r7_1_2_3_0_3_0_1, f2436_done_r7_1_2_3_0_3_0_2, f2436_done_r7_1_2_3_0_3_0_3]
def f2436_state_r7_1_2_3_0_3_1 : CutState := ⟨12,[6176,9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[146]),(false,[546]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[276]),(false,[]),(false,[8260]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_3_0_3_1 : frontier 4 1 f2436_state_r7_1_2_3_0_3_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_1 : cutEval 4 f2436_state_r7_1_2_3_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_0_3_1]
  rfl
def f2436_state_r7_1_2_3_0_3_2 : CutState := ⟨12,[9248,8705,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,2081,4129]),(false,[138,522,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_0_3_2 : frontier 4 1 f2436_state_r7_1_2_3_0_3_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_0_3_2 : cutEval 4 f2436_state_r7_1_2_3_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_0_3_2]
  rfl
end ShanDenseSearch
