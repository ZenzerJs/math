import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block18
import F2436Rep0Block19
import F2436Rep0Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_1_0 : CutState := ⟨14,[9217,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_1_0 : frontier 4 1 f2436_state_r0_0_2_1_0 = [f2436_state_r0_0_2_1_0_0, f2436_state_r0_0_2_1_0_1, f2436_state_r0_0_2_1_0_2, f2436_state_r0_0_2_1_0_3] := by decide +kernel
theorem f2436_done_r0_0_2_1_0 : cutEval 4 f2436_state_r0_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_0]
  simp [f2436_done_r0_0_2_1_0_0, f2436_done_r0_0_2_1_0_1, f2436_done_r0_0_2_1_0_2, f2436_done_r0_0_2_1_0_3]
def f2436_state_r0_0_2_1_1 : CutState := ⟨14,[9220,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[322]),(false,[140,524,2060,4108]),(false,[532]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_1_1 : frontier 4 3 f2436_state_r0_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_1 : cutEval 4 f2436_state_r0_0_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_1_1]
  rfl
def f2436_state_r0_0_2_1_2 : CutState := ⟨14,[9232,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[162,290,1058]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_0_2_1_2 : frontier 4 3 f2436_state_r0_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_2 : cutEval 4 f2436_state_r0_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_1_2]
  rfl
def f2436_state_r0_0_2_1_3 : CutState := ⟨14,[9248,8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,274,1042]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_0_2_1_3 : frontier 4 3 f2436_state_r0_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_3 : cutEval 4 f2436_state_r0_0_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_1_3]
  rfl
def f2436_state_r0_0_2_1_4 : CutState := ⟨14,[8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_2_1_4 : frontier 4 1 f2436_state_r0_0_2_1_4 = [] := by decide +kernel
theorem f2436_done_r0_0_2_1_4 : cutEval 4 f2436_state_r0_0_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1_4]
  rfl
def f2436_state_r0_0_2_1 : CutState := ⟨15,[8706,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_2_1 : frontier 4 1 f2436_state_r0_0_2_1 = [f2436_state_r0_0_2_1_0, f2436_state_r0_0_2_1_1, f2436_state_r0_0_2_1_2, f2436_state_r0_0_2_1_3, f2436_state_r0_0_2_1_4] := by decide +kernel
theorem f2436_done_r0_0_2_1 : cutEval 4 f2436_state_r0_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_1]
  simp [f2436_done_r0_0_2_1_0, f2436_done_r0_0_2_1_1, f2436_done_r0_0_2_1_2, f2436_done_r0_0_2_1_3, f2436_done_r0_0_2_1_4]
def f2436_state_r0_0_2_2_0_0_0 : CutState := ⟨12,[10242,6152,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[546,1058]),(false,[]),(false,[140,1036]),(false,[276,2068]),(false,[292,2084]),(false,[324]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r0_0_2_2_0_0_0 : frontier 4 4 f2436_state_r0_0_2_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_0_0 : cutEval 4 f2436_state_r0_0_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_2_0_0_0]
  rfl
def f2436_state_r0_0_2_2_0_0_1_0 : CutState := ⟨11,[145,10256,6152,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,1036]),(false,[276,1044,4116]),(false,[292,2084]),(false,[196,324]),(false,[336]),(false,[])],0,10⟩
theorem f2436_children_r0_0_2_2_0_0_1_0 : frontier 4 2 f2436_state_r0_0_2_2_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_0_1_0 : cutEval 4 f2436_state_r0_0_2_2_0_0_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_2_0_0_1_0]
  rfl
end ShanDenseSearch
