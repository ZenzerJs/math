import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block16
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_0_2_2 : CutState := ⟨13,[6152,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_0_2_2 : frontier 4 1 f2436_state_r3_0_2_0_2_2 = [f2436_state_r3_0_2_0_2_2_0, f2436_state_r3_0_2_0_2_2_1, f2436_state_r3_0_2_0_2_2_2, f2436_state_r3_0_2_0_2_2_3] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_2 : cutEval 4 f2436_state_r3_0_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_2]
  simp [f2436_done_r3_0_2_0_2_2_0, f2436_done_r3_0_2_0_2_2_1, f2436_done_r3_0_2_0_2_2_2, f2436_done_r3_0_2_0_2_2_3]
def f2436_state_r3_0_2_0_2_3 : CutState := ⟨13,[6160,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042]),(false,[546]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044]),(false,[548]),(false,[196,2116,4164]),(false,[208,336,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_0_2_3 : frontier 4 6 f2436_state_r3_0_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_3 : cutEval 4 f2436_state_r3_0_2_0_2_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r3_0_2_0_2_3]
  rfl
def f2436_state_r3_0_2_0_2_4_0_0 : CutState := ⟨11,[145,10242,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522,1034,4106]),(false,[274,4114]),(false,[546,1058]),(false,[194,4162]),(false,[140,1036,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[2116]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r3_0_2_0_2_4_0_0 : frontier 4 4 f2436_state_r3_0_2_0_2_4_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_0_0 : cutEval 4 f2436_state_r3_0_2_0_2_4_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_2_4_0_0]
  rfl
def f2436_state_r3_0_2_0_2_4_0_1 : CutState := ⟨11,[1041,10242,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[4162]),(false,[140,524,1036,2060]),(false,[276,2068]),(false,[8228]),(false,[2116]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r3_0_2_0_2_4_0_1 : frontier 4 4 f2436_state_r3_0_2_0_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_0_1 : cutEval 4 f2436_state_r3_0_2_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_2_4_0_1]
  rfl
def f2436_state_r3_0_2_0_2_4_0_2 : CutState := ⟨11,[10242,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[2116]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_2_4_0_2 : frontier 4 4 f2436_state_r3_0_2_0_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_0_2 : cutEval 4 f2436_state_r3_0_2_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_2_4_0_2]
  rfl
def f2436_state_r3_0_2_0_2_4_0 : CutState := ⟨12,[10242,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[2116]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_2_4_0 : frontier 4 1 f2436_state_r3_0_2_0_2_4_0 = [f2436_state_r3_0_2_0_2_4_0_0, f2436_state_r3_0_2_0_2_4_0_1, f2436_state_r3_0_2_0_2_4_0_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_0 : cutEval 4 f2436_state_r3_0_2_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_4_0]
  simp [f2436_done_r3_0_2_0_2_4_0_0, f2436_done_r3_0_2_0_2_4_0_1, f2436_done_r3_0_2_0_2_4_0_2]
def f2436_state_r3_0_2_0_2_4_1_0 : CutState := ⟨11,[145,10244,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[276,4116]),(false,[548,1060]),(false,[196,4164]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r3_0_2_0_2_4_1_0 : frontier 4 5 f2436_state_r3_0_2_0_2_4_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_1_0 : cutEval 4 f2436_state_r3_0_2_0_2_4_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_2_0_2_4_1_0]
  rfl
def f2436_state_r3_0_2_0_2_4_1_1 : CutState := ⟨11,[1041,10244,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034,2058]),(false,[274,2066]),(false,[8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[148,276,4116]),(false,[548,1060]),(false,[4164]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r3_0_2_0_2_4_1_1 : frontier 4 4 f2436_state_r3_0_2_0_2_4_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_1_1 : cutEval 4 f2436_state_r3_0_2_0_2_4_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_2_4_1_1]
  rfl
end ShanDenseSearch
