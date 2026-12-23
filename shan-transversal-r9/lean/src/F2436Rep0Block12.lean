import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_1_3_0_1 : CutState := ⟨13,[6160,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042]),(false,[]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044]),(false,[548]),(false,[196]),(false,[208,336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_1_3_0_1 : frontier 4 2 f2436_state_r0_0_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_1 : cutEval 4 f2436_state_r0_0_1_3_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_1_3_0_1]
  rfl
def f2436_state_r0_0_1_3_0_2_0 : CutState := ⟨12,[10242,6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[274]),(false,[1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[]),(false,[]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],0,11⟩
theorem f2436_children_r0_0_1_3_0_2_0 : frontier 4 1 f2436_state_r0_0_1_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_0 : cutEval 4 f2436_state_r0_0_1_3_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_3_0_2_0]
  rfl
def f2436_state_r0_0_1_3_0_2_1_0 : CutState := ⟨11,[145,10248,6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,266,4106]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,4108]),(false,[2068,4116]),(false,[1060]),(false,[196]),(false,[336,2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_1_3_0_2_1_0 : frontier 4 3 f2436_state_r0_0_1_3_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_1_0 : cutEval 4 f2436_state_r0_0_1_3_0_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_3_0_2_1_0]
  rfl
def f2436_state_r0_0_1_3_0_2_1_1 : CutState := ⟨11,[4113,10248,6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266,1034,4106]),(false,[274,2066]),(false,[8226]),(false,[194,322,8258]),(false,[140,524,1036,4108]),(false,[148,2068]),(false,[548]),(false,[196]),(false,[336,2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_1_3_0_2_1_1 : frontier 4 4 f2436_state_r0_0_1_3_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_1_1 : cutEval 4 f2436_state_r0_0_1_3_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_1_3_0_2_1_1]
  rfl
def f2436_state_r0_0_1_3_0_2_1_2 : CutState := ⟨11,[10248,6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,4108]),(false,[148,2068,4116]),(false,[548,1060]),(false,[196]),(false,[336,2128]),(false,[8288])],0,11⟩
theorem f2436_children_r0_0_1_3_0_2_1_2 : frontier 4 3 f2436_state_r0_0_1_3_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_1_2 : cutEval 4 f2436_state_r0_0_1_3_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_3_0_2_1_2]
  rfl
def f2436_state_r0_0_1_3_0_2_1 : CutState := ⟨12,[10248,6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,4108]),(false,[148,2068,4116]),(false,[548,1060]),(false,[196]),(false,[336,2128]),(false,[8288])],0,11⟩
theorem f2436_children_r0_0_1_3_0_2_1 : frontier 4 1 f2436_state_r0_0_1_3_0_2_1 = [f2436_state_r0_0_1_3_0_2_1_0, f2436_state_r0_0_1_3_0_2_1_1, f2436_state_r0_0_1_3_0_2_1_2] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_1 : cutEval 4 f2436_state_r0_0_1_3_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_3_0_2_1]
  simp [f2436_done_r0_0_1_3_0_2_1_0, f2436_done_r0_0_1_3_0_2_1_1, f2436_done_r0_0_1_3_0_2_1_2]
def f2436_state_r0_0_1_3_0_2_2 : CutState := ⟨12,[6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[548,1060]),(false,[196]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_1_3_0_2_2 : frontier 4 1 f2436_state_r0_0_1_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2_2 : cutEval 4 f2436_state_r0_0_1_3_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_3_0_2_2]
  rfl
def f2436_state_r0_0_1_3_0_2 : CutState := ⟨13,[6176,9217,8720,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[548,1060]),(false,[196]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_1_3_0_2 : frontier 4 1 f2436_state_r0_0_1_3_0_2 = [f2436_state_r0_0_1_3_0_2_0, f2436_state_r0_0_1_3_0_2_1, f2436_state_r0_0_1_3_0_2_2] := by decide +kernel
theorem f2436_done_r0_0_1_3_0_2 : cutEval 4 f2436_state_r0_0_1_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_3_0_2]
  simp [f2436_done_r0_0_1_3_0_2_0, f2436_done_r0_0_1_3_0_2_1, f2436_done_r0_0_1_3_0_2_2]
end ShanDenseSearch
