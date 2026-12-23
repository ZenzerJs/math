import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block19
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_1_0_2_1_0 : CutState := ⟨11,[145,10256,6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,1034,2058,4106]),(false,[274,4114]),(false,[290]),(false,[194,322]),(false,[140,524,4108]),(false,[532]),(false,[8228]),(false,[8260]),(false,[336]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_0_2_1_0_2_1_0 : frontier 4 3 f2436_state_r0_0_2_1_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_1_0 : cutEval 4 f2436_state_r0_0_2_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_1_0_2_1_0]
  rfl
def f2436_state_r0_0_2_1_0_2_1_1 : CutState := ⟨11,[529,10256,6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,1034,2058,4106]),(false,[146,274,4114]),(false,[290]),(false,[322]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[8228]),(false,[8260]),(false,[336]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_0_2_1_0_2_1_1 : frontier 4 2 f2436_state_r0_0_2_1_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_1_1 : cutEval 4 f2436_state_r0_0_2_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_1_0_2_1_1]
  rfl
def f2436_state_r0_0_2_1_0_2_1_2 : CutState := ⟨11,[4113,10256,6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,274]),(false,[290]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[8228]),(false,[8260]),(false,[336]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_2_1_0_2_1_2 : frontier 4 4 f2436_state_r0_0_2_1_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_1_2 : cutEval 4 f2436_state_r0_0_2_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_1_0_2_1_2]
  rfl
def f2436_state_r0_0_2_1_0_2_1_3 : CutState := ⟨11,[10256,6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,274,4114]),(false,[290]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[8228]),(false,[8260]),(false,[336]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_0_2_1_0_2_1_3 : frontier 4 3 f2436_state_r0_0_2_1_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_1_3 : cutEval 4 f2436_state_r0_0_2_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_1_0_2_1_3]
  rfl
def f2436_state_r0_0_2_1_0_2_1 : CutState := ⟨12,[10256,6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,274,4114]),(false,[290]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[8228]),(false,[8260]),(false,[336]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_0_2_1_0_2_1 : frontier 4 1 f2436_state_r0_0_2_1_0_2_1 = [f2436_state_r0_0_2_1_0_2_1_0, f2436_state_r0_0_2_1_0_2_1_1, f2436_state_r0_0_2_1_0_2_1_2, f2436_state_r0_0_2_1_0_2_1_3] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_1 : cutEval 4 f2436_state_r0_0_2_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_2_1]
  simp [f2436_done_r0_0_2_1_0_2_1_0, f2436_done_r0_0_2_1_0_2_1_1, f2436_done_r0_0_2_1_0_2_1_2, f2436_done_r0_0_2_1_0_2_1_3]
def f2436_state_r0_0_2_1_0_2_2 : CutState := ⟨12,[6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_0_2_1_0_2_2 : frontier 4 1 f2436_state_r0_0_2_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2_2 : cutEval 4 f2436_state_r0_0_2_1_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_2_2]
  rfl
def f2436_state_r0_0_2_1_0_2 : CutState := ⟨13,[6176,9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_0_2_1_0_2 : frontier 4 1 f2436_state_r0_0_2_1_0_2 = [f2436_state_r0_0_2_1_0_2_0, f2436_state_r0_0_2_1_0_2_1, f2436_state_r0_0_2_1_0_2_2] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_2 : cutEval 4 f2436_state_r0_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_2]
  simp [f2436_done_r0_0_2_1_0_2_0, f2436_done_r0_0_2_1_0_2_1, f2436_done_r0_0_2_1_0_2_2]
def f2436_state_r0_0_2_1_0_3 : CutState := ⟨13,[9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_1_0_3 : frontier 4 1 f2436_state_r0_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_0_3 : cutEval 4 f2436_state_r0_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0_3]
  rfl
end ShanDenseSearch
