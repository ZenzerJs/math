import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block15
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_3_1_1_1_1 : CutState := ⟨11,[1041,10244,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,1034]),(false,[274,8210]),(false,[2082]),(false,[322,2114]),(false,[140,524,1036]),(false,[148,4116]),(false,[548,4132]),(false,[4164]),(false,[208,336]),(false,[])],0,10⟩
theorem f2436_children_r12_0_2_3_1_1_1_1 : frontier 4 4 f2436_state_r12_0_2_3_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_1_1 : cutEval 4 f2436_state_r12_0_2_3_1_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_1_1_1_1]
  rfl
def f2436_state_r12_0_2_3_1_1_1_2 : CutState := ⟨11,[4113,10244,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[148,1044]),(false,[4132]),(false,[4164]),(false,[208,336]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_1_1_1_2 : frontier 4 4 f2436_state_r12_0_2_3_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_1_2 : cutEval 4 f2436_state_r12_0_2_3_1_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_1_1_1_2]
  rfl
def f2436_state_r12_0_2_3_1_1_1_3 : CutState := ⟨11,[8209,10244,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[274]),(false,[2082]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,4132]),(false,[4164]),(false,[208]),(false,[2144])],0,10⟩
theorem f2436_children_r12_0_2_3_1_1_1_3 : frontier 4 4 f2436_state_r12_0_2_3_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_1_3 : cutEval 4 f2436_state_r12_0_2_3_1_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_1_1_1_3]
  rfl
def f2436_state_r12_0_2_3_1_1_1_4 : CutState := ⟨11,[10244,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,4132]),(false,[4164]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_3_1_1_1_4 : frontier 4 4 f2436_state_r12_0_2_3_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_1_4 : cutEval 4 f2436_state_r12_0_2_3_1_1_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_3_1_1_1_4]
  rfl
def f2436_state_r12_0_2_3_1_1_1 : CutState := ⟨12,[10244,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,4132]),(false,[4164]),(false,[208,336]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_3_1_1_1 : frontier 4 1 f2436_state_r12_0_2_3_1_1_1 = [f2436_state_r12_0_2_3_1_1_1_0, f2436_state_r12_0_2_3_1_1_1_1, f2436_state_r12_0_2_3_1_1_1_2, f2436_state_r12_0_2_3_1_1_1_3, f2436_state_r12_0_2_3_1_1_1_4] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_1 : cutEval 4 f2436_state_r12_0_2_3_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_1_1_1]
  simp [f2436_done_r12_0_2_3_1_1_1_0, f2436_done_r12_0_2_3_1_1_1_1, f2436_done_r12_0_2_3_1_1_1_2, f2436_done_r12_0_2_3_1_1_1_3, f2436_done_r12_0_2_3_1_1_1_4]
def f2436_state_r12_0_2_3_1_1_2 : CutState := ⟨12,[10272,6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[274,8210]),(false,[]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[]),(false,[548,4132]),(false,[2116,4164]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r12_0_2_3_1_1_2 : frontier 4 1 f2436_state_r12_0_2_3_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_2 : cutEval 4 f2436_state_r12_0_2_3_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_1_1_2]
  rfl
def f2436_state_r12_0_2_3_1_1_3 : CutState := ⟨12,[6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_1_1_3 : frontier 4 1 f2436_state_r12_0_2_3_1_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1_3 : cutEval 4 f2436_state_r12_0_2_3_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_1_1_3]
  rfl
def f2436_state_r12_0_2_3_1_1 : CutState := ⟨13,[6152,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336]),(false,[2144])],1,11⟩
theorem f2436_children_r12_0_2_3_1_1 : frontier 4 1 f2436_state_r12_0_2_3_1_1 = [f2436_state_r12_0_2_3_1_1_0, f2436_state_r12_0_2_3_1_1_1, f2436_state_r12_0_2_3_1_1_2, f2436_state_r12_0_2_3_1_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_3_1_1 : cutEval 4 f2436_state_r12_0_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_3_1_1]
  simp [f2436_done_r12_0_2_3_1_1_0, f2436_done_r12_0_2_3_1_1_1, f2436_done_r12_0_2_3_1_1_2, f2436_done_r12_0_2_3_1_1_3]
end ShanDenseSearch
