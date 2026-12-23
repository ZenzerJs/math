import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_0_0_1_1_2 : CutState := ⟨11,[10256,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[290,8226]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r12_0_2_0_0_1_1_2 : frontier 4 4 f2436_state_r12_0_2_0_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_1_2 : cutEval 4 f2436_state_r12_0_2_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_1_2]
  rfl
def f2436_state_r12_0_2_0_0_1_1 : CutState := ⟨12,[10256,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[290,8226]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r12_0_2_0_0_1_1 : frontier 4 1 f2436_state_r12_0_2_0_0_1_1 = [f2436_state_r12_0_2_0_0_1_1_0, f2436_state_r12_0_2_0_0_1_1_1, f2436_state_r12_0_2_0_0_1_1_2] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_1 : cutEval 4 f2436_state_r12_0_2_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0_1_1]
  simp [f2436_done_r12_0_2_0_0_1_1_0, f2436_done_r12_0_2_0_0_1_1_1, f2436_done_r12_0_2_0_0_1_1_2]
def f2436_state_r12_0_2_0_0_1_2_0 : CutState := ⟨11,[145,10272,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,1034]),(false,[274,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,1036]),(false,[2068]),(false,[548]),(false,[2116]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r12_0_2_0_0_1_2_0 : frontier 4 4 f2436_state_r12_0_2_0_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_2_0 : cutEval 4 f2436_state_r12_0_2_0_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_2_0]
  rfl
def f2436_state_r12_0_2_0_0_1_2_1 : CutState := ⟨11,[1041,10272,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,1034]),(false,[274,8210]),(false,[162,290,1058,4130]),(false,[194]),(false,[140,524,1036]),(false,[2068]),(false,[548]),(false,[2116]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r12_0_2_0_0_1_2_1 : frontier 4 3 f2436_state_r12_0_2_0_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_2_1 : cutEval 4 f2436_state_r12_0_2_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_0_0_1_2_1]
  rfl
def f2436_state_r12_0_2_0_0_1_2_2 : CutState := ⟨11,[8209,10272,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034]),(false,[274]),(false,[162,290,4130]),(false,[194,4162]),(false,[524,1036]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_2_0_0_1_2_2 : frontier 4 4 f2436_state_r12_0_2_0_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_2_2 : cutEval 4 f2436_state_r12_0_2_0_0_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_2_2]
  rfl
def f2436_state_r12_0_2_0_0_1_2_3 : CutState := ⟨11,[10272,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034]),(false,[274,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_0_0_1_2_3 : frontier 4 4 f2436_state_r12_0_2_0_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_2_3 : cutEval 4 f2436_state_r12_0_2_0_0_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_0_0_1_2_3]
  rfl
def f2436_state_r12_0_2_0_0_1_2 : CutState := ⟨12,[10272,6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034]),(false,[274,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,524,1036]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_0_0_1_2 : frontier 4 1 f2436_state_r12_0_2_0_0_1_2 = [f2436_state_r12_0_2_0_0_1_2_0, f2436_state_r12_0_2_0_0_1_2_1, f2436_state_r12_0_2_0_0_1_2_2, f2436_state_r12_0_2_0_0_1_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_2 : cutEval 4 f2436_state_r12_0_2_0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0_1_2]
  simp [f2436_done_r12_0_2_0_0_1_2_0, f2436_done_r12_0_2_0_0_1_2_1, f2436_done_r12_0_2_0_0_1_2_2, f2436_done_r12_0_2_0_0_1_2_3]
def f2436_state_r12_0_2_0_0_1_3 : CutState := ⟨12,[6152,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_0_2_0_0_1_3 : frontier 4 1 f2436_state_r12_0_2_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_0_0_1_3 : cutEval 4 f2436_state_r12_0_2_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_0_0_1_3]
  rfl
end ShanDenseSearch
