import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_3_0_0 : CutState := ⟨13,[6146,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,1042,8210]),(false,[546]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_0_0 : frontier 4 5 f2436_state_r12_0_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_0 : cutEval 4 f2436_state_r12_0_2_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_3_0_0]
  rfl
def f2436_state_r12_0_2_3_0_1 : CutState := ⟨13,[6148,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[148,276,1044,8212]),(false,[548]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_0_1 : frontier 4 5 f2436_state_r12_0_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_1 : cutEval 4 f2436_state_r12_0_2_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_3_0_1]
  rfl
def f2436_state_r12_0_2_3_0_2_0_0 : CutState := ⟨11,[145,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522,1034]),(false,[274,1042,4114]),(false,[546,4130]),(false,[194,4162]),(false,[140,1036]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_0_2_0_0 : frontier 4 4 f2436_state_r12_0_2_3_0_2_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_0 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_0_2_0_0]
  rfl
def f2436_state_r12_0_2_3_0_2_0_1_0 : CutState := ⟨10,[161,1041,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[138,522,1034]),(false,[146,274,4114]),(false,[546,4130]),(false,[194]),(false,[140,1036]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,9⟩
theorem f2436_children_r12_0_2_3_0_2_0_1_0 : frontier 4 4 f2436_state_r12_0_2_3_0_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_1_0 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_0_2_0_1_0]
  rfl
def f2436_state_r12_0_2_3_0_2_0_1_1 : CutState := ⟨10,[8225,1041,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[522,1034]),(false,[146,274,4114]),(false,[546,4130]),(false,[4162]),(false,[524,1036]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,9⟩
theorem f2436_children_r12_0_2_3_0_2_0_1_1 : frontier 4 3 f2436_state_r12_0_2_3_0_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_1_1 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_3_0_2_0_1_1]
  rfl
def f2436_state_r12_0_2_3_0_2_0_1_2 : CutState := ⟨10,[1041,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[138,522,1034]),(false,[146,274,4114]),(false,[546,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_0_2_0_1_2 : frontier 4 3 f2436_state_r12_0_2_3_0_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_1_2 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_3_0_2_0_1_2]
  rfl
def f2436_state_r12_0_2_3_0_2_0_1 : CutState := ⟨11,[1041,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034]),(false,[146,274,4114]),(false,[546,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_0_2_0_1 : frontier 4 1 f2436_state_r12_0_2_3_0_2_0_1 = [f2436_state_r12_0_2_3_0_2_0_1_0, f2436_state_r12_0_2_3_0_2_0_1_1, f2436_state_r12_0_2_3_0_2_0_1_2] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_1 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_0_2_0_1]
  simp [f2436_done_r12_0_2_3_0_2_0_1_0, f2436_done_r12_0_2_3_0_2_0_1_1, f2436_done_r12_0_2_3_0_2_0_1_2]
def f2436_state_r12_0_2_3_0_2_0_2 : CutState := ⟨11,[8209,10242,6152,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522,1034]),(false,[146,274,1042,4114]),(false,[546,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[276]),(false,[2084]),(false,[2116]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_0_2_0_2 : frontier 4 4 f2436_state_r12_0_2_3_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_0_2_0_2 : cutEval 4 f2436_state_r12_0_2_3_0_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_0_2_0_2]
  rfl
end ShanDenseSearch
