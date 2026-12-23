import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_3_2_1_0_4 : CutState := ⟨11,[10242,6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,522,1034]),(false,[146,1042,4114]),(false,[546,4130]),(false,[4162]),(false,[140,1036]),(false,[276,8212]),(false,[2084]),(false,[324,2116,8260]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_3_2_1_0_4 : frontier 4 3 f2436_state_r12_0_2_3_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1_0_4 : cutEval 4 f2436_state_r12_0_2_3_2_1_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_3_2_1_0_4]
  rfl
def f2436_state_r12_0_2_3_2_1_0 : CutState := ⟨12,[10242,6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034]),(false,[146,1042,4114]),(false,[546,4130]),(false,[4162]),(false,[140,1036]),(false,[276,8212]),(false,[2084]),(false,[324,2116,8260]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_3_2_1_0 : frontier 4 1 f2436_state_r12_0_2_3_2_1_0 = [f2436_state_r12_0_2_3_2_1_0_0, f2436_state_r12_0_2_3_2_1_0_1, f2436_state_r12_0_2_3_2_1_0_2, f2436_state_r12_0_2_3_2_1_0_3, f2436_state_r12_0_2_3_2_1_0_4] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1_0 : cutEval 4 f2436_state_r12_0_2_3_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_1_0]
  simp [f2436_done_r12_0_2_3_2_1_0_0, f2436_done_r12_0_2_3_2_1_0_1, f2436_done_r12_0_2_3_2_1_0_2, f2436_done_r12_0_2_3_2_1_0_3, f2436_done_r12_0_2_3_2_1_0_4]
def f2436_state_r12_0_2_3_2_1_1 : CutState := ⟨12,[10244,6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,276,1044]),(false,[]),(false,[196,324]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_3_2_1_1 : frontier 4 1 f2436_state_r12_0_2_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1_1 : cutEval 4 f2436_state_r12_0_2_3_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_1_1]
  rfl
def f2436_state_r12_0_2_3_2_1_2 : CutState := ⟨12,[10272,6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,522,1034]),(false,[]),(false,[546,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,8212]),(false,[]),(false,[196,324,2116,8260]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_3_2_1_2 : frontier 4 1 f2436_state_r12_0_2_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1_2 : cutEval 4 f2436_state_r12_0_2_3_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_1_2]
  rfl
def f2436_state_r12_0_2_3_2_1_3 : CutState := ⟨12,[6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_2_1_3 : frontier 4 1 f2436_state_r12_0_2_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1_3 : cutEval 4 f2436_state_r12_0_2_3_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_1_3]
  rfl
def f2436_state_r12_0_2_3_2_1 : CutState := ⟨13,[6152,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_2_1 : frontier 4 1 f2436_state_r12_0_2_3_2_1 = [f2436_state_r12_0_2_3_2_1_0, f2436_state_r12_0_2_3_2_1_1, f2436_state_r12_0_2_3_2_1_2, f2436_state_r12_0_2_3_2_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_1 : cutEval 4 f2436_state_r12_0_2_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_1]
  simp [f2436_done_r12_0_2_3_2_1_0, f2436_done_r12_0_2_3_2_1_1, f2436_done_r12_0_2_3_2_1_2, f2436_done_r12_0_2_3_2_1_3]
def f2436_state_r12_0_2_3_2_2 : CutState := ⟨13,[6176,4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276]),(false,[]),(false,[196,324,2116,8260]),(false,[336]),(false,[])],1,11⟩
theorem f2436_children_r12_0_2_3_2_2 : frontier 4 1 f2436_state_r12_0_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_2 : cutEval 4 f2436_state_r12_0_2_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_2]
  rfl
def f2436_state_r12_0_2_3_2_3 : CutState := ⟨13,[4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r12_0_2_3_2_3 : frontier 4 1 f2436_state_r12_0_2_3_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_2_3 : cutEval 4 f2436_state_r12_0_2_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_2_3]
  rfl
end ShanDenseSearch
