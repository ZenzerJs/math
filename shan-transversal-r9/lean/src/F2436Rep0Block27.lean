import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_3_0_2_0_1 : CutState := ⟨11,[4113,10242,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034,4106]),(false,[146,274]),(false,[1058]),(false,[194,322]),(false,[140,524,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[324,8260]),(false,[336,2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_2_3_0_2_0_1 : frontier 4 4 f2436_state_r0_0_2_3_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_0_1 : cutEval 4 f2436_state_r0_0_2_3_0_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_3_0_2_0_1]
  rfl
def f2436_state_r0_0_2_3_0_2_0_2 : CutState := ⟨11,[10242,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[324,8260]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_2_3_0_2_0_2 : frontier 4 4 f2436_state_r0_0_2_3_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_0_2 : cutEval 4 f2436_state_r0_0_2_3_0_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_3_0_2_0_2]
  rfl
def f2436_state_r0_0_2_3_0_2_0 : CutState := ⟨12,[10242,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,522,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[276,2068]),(false,[8228]),(false,[324,8260]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_2_3_0_2_0 : frontier 4 1 f2436_state_r0_0_2_3_0_2_0 = [f2436_state_r0_0_2_3_0_2_0_0, f2436_state_r0_0_2_3_0_2_0_1, f2436_state_r0_0_2_3_0_2_0_2] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_0 : cutEval 4 f2436_state_r0_0_2_3_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_3_0_2_0]
  simp [f2436_done_r0_0_2_3_0_2_0_0, f2436_done_r0_0_2_3_0_2_0_1, f2436_done_r0_0_2_3_0_2_0_2]
def f2436_state_r0_0_2_3_0_2_1_0 : CutState := ⟨11,[145,10244,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[276,4116]),(false,[548,1060]),(false,[196,324]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r0_0_2_3_0_2_1_0 : frontier 4 4 f2436_state_r0_0_2_3_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_1_0 : cutEval 4 f2436_state_r0_0_2_3_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_3_0_2_1_0]
  rfl
def f2436_state_r0_0_2_3_0_2_1_1 : CutState := ⟨11,[4113,10244,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[148,276]),(false,[1060]),(false,[196,324]),(false,[336,2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_2_3_0_2_1_1 : frontier 4 4 f2436_state_r0_0_2_3_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_1_1 : cutEval 4 f2436_state_r0_0_2_3_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_3_0_2_1_1]
  rfl
def f2436_state_r0_0_2_3_0_2_1_2 : CutState := ⟨11,[10244,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[148,276,4116]),(false,[548,1060]),(false,[196,324]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_2_3_0_2_1_2 : frontier 4 3 f2436_state_r0_0_2_3_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_1_2 : cutEval 4 f2436_state_r0_0_2_3_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_3_0_2_1_2]
  rfl
def f2436_state_r0_0_2_3_0_2_1 : CutState := ⟨12,[10244,6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[148,276,4116]),(false,[548,1060]),(false,[196,324]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r0_0_2_3_0_2_1 : frontier 4 1 f2436_state_r0_0_2_3_0_2_1 = [f2436_state_r0_0_2_3_0_2_1_0, f2436_state_r0_0_2_3_0_2_1_1, f2436_state_r0_0_2_3_0_2_1_2] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_1 : cutEval 4 f2436_state_r0_0_2_3_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_3_0_2_1]
  simp [f2436_done_r0_0_2_3_0_2_1_0, f2436_done_r0_0_2_3_0_2_1_1, f2436_done_r0_0_2_3_0_2_1_2]
def f2436_state_r0_0_2_3_0_2_2 : CutState := ⟨12,[6176,9217,8720,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[546,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[548,1060,8228]),(false,[196,324,8260]),(false,[336,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r0_0_2_3_0_2_2 : frontier 4 1 f2436_state_r0_0_2_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_3_0_2_2 : cutEval 4 f2436_state_r0_0_2_3_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_3_0_2_2]
  rfl
end ShanDenseSearch
