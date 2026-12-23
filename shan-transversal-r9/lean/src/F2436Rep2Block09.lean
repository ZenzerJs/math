import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_1_0_0_1 : CutState := ⟨12,[10244,6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[274,2066,8210]),(false,[290,2082,8226]),(false,[322,8258]),(false,[140,524,1036]),(false,[148,532,1044,4116]),(false,[164,548,1060,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_1_0_0_1 : frontier 4 4 f2436_state_r2_0_2_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0_1 : cutEval 4 f2436_state_r2_0_2_1_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_1_0_0_1]
  rfl
def f2436_state_r2_0_2_1_0_0_2 : CutState := ⟨12,[10256,6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042]),(false,[290,2082,8226]),(false,[194,322,8258]),(false,[140,524,1036]),(false,[148,532,1044,4116]),(false,[2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_0_2_1_0_0_2 : frontier 4 4 f2436_state_r2_0_2_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0_2 : cutEval 4 f2436_state_r2_0_2_1_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_1_0_0_2]
  rfl
def f2436_state_r2_0_2_1_0_0_3 : CutState := ⟨12,[10272,6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[274,2066,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036]),(false,[2068]),(false,[164,548,1060,4132]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_0_2_1_0_0_3 : frontier 4 4 f2436_state_r2_0_2_1_0_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0_3 : cutEval 4 f2436_state_r2_0_2_1_0_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_1_0_0_3]
  rfl
def f2436_state_r2_0_2_1_0_0_4 : CutState := ⟨12,[6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,524,1036]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_1_0_0_4 : frontier 4 1 f2436_state_r2_0_2_1_0_0_4 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0_4 : cutEval 4 f2436_state_r2_0_2_1_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_1_0_0_4]
  rfl
def f2436_state_r2_0_2_1_0_0 : CutState := ⟨13,[6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,524,1036]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_1_0_0 : frontier 4 1 f2436_state_r2_0_2_1_0_0 = [f2436_state_r2_0_2_1_0_0_0, f2436_state_r2_0_2_1_0_0_1, f2436_state_r2_0_2_1_0_0_2, f2436_state_r2_0_2_1_0_0_3, f2436_state_r2_0_2_1_0_0_4] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0 : cutEval 4 f2436_state_r2_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_1_0_0]
  simp [f2436_done_r2_0_2_1_0_0_0, f2436_done_r2_0_2_1_0_0_1, f2436_done_r2_0_2_1_0_0_2, f2436_done_r2_0_2_1_0_0_3, f2436_done_r2_0_2_1_0_0_4]
def f2436_state_r2_0_2_1_0_1 : CutState := ⟨13,[6160,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,529]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[162,290,2082]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044]),(false,[164,548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r2_0_2_1_0_1 : frontier 4 5 f2436_state_r2_0_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_1 : cutEval 4 f2436_state_r2_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_2_1_0_1]
  rfl
def f2436_state_r2_0_2_1_0_2 : CutState := ⟨13,[6176,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058]),(false,[146,274,2066]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,2068,4116]),(false,[164,548,1060]),(false,[]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r2_0_2_1_0_2 : frontier 4 5 f2436_state_r2_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_2 : cutEval 4 f2436_state_r2_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_2_1_0_2]
  rfl
def f2436_state_r2_0_2_1_0_3 : CutState := ⟨13,[9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_0_2_1_0_3 : frontier 4 1 f2436_state_r2_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_3 : cutEval 4 f2436_state_r2_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_1_0_3]
  rfl
end ShanDenseSearch
