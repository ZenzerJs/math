import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block25
import F2436Rep3Block26
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_1_2_4 : CutState := ⟨13,[8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_1_2_4 : frontier 4 1 f2436_state_r3_0_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_4 : cutEval 4 f2436_state_r3_0_2_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_4]
  rfl
def f2436_state_r3_0_2_1_2 : CutState := ⟨14,[8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_1_2 : frontier 4 1 f2436_state_r3_0_2_1_2 = [f2436_state_r3_0_2_1_2_0, f2436_state_r3_0_2_1_2_1, f2436_state_r3_0_2_1_2_2, f2436_state_r3_0_2_1_2_3, f2436_state_r3_0_2_1_2_4] := by decide +kernel
theorem f2436_done_r3_0_2_1_2 : cutEval 4 f2436_state_r3_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2]
  simp [f2436_done_r3_0_2_1_2_0, f2436_done_r3_0_2_1_2_1, f2436_done_r3_0_2_1_2_2, f2436_done_r3_0_2_1_2_3, f2436_done_r3_0_2_1_2_4]
def f2436_state_r3_0_2_1_3_0 : CutState := ⟨13,[6148,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,524,1036]),(false,[532,1044]),(false,[164,1060]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_3_0 : frontier 4 1 f2436_state_r3_0_2_1_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_0 : cutEval 4 f2436_state_r3_0_2_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_0]
  rfl
def f2436_state_r3_0_2_1_3_1_0 : CutState := ⟨12,[10242,6152,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042]),(false,[162,290,1058]),(false,[194,322]),(false,[140,524,1036]),(false,[]),(false,[2084]),(false,[2116]),(false,[]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_1_0 : frontier 4 1 f2436_state_r3_0_2_1_3_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_1_0 : cutEval 4 f2436_state_r3_0_2_1_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_1_0]
  rfl
def f2436_state_r3_0_2_1_3_1_1 : CutState := ⟨12,[10244,6152,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_1_1 : frontier 4 4 f2436_state_r3_0_2_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_1_1 : cutEval 4 f2436_state_r3_0_2_1_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_3_1_1]
  rfl
def f2436_state_r3_0_2_1_3_1_2 : CutState := ⟨12,[10256,6152,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042]),(false,[290,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,1044]),(false,[2084]),(false,[2116,4164]),(false,[]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_1_2 : frontier 4 4 f2436_state_r3_0_2_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_1_2 : cutEval 4 f2436_state_r3_0_2_1_3_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_3_1_2]
  rfl
def f2436_state_r3_0_2_1_3_1_3 : CutState := ⟨12,[6152,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_3_1_3 : frontier 4 1 f2436_state_r3_0_2_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_1_3 : cutEval 4 f2436_state_r3_0_2_1_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_1_3]
  rfl
def f2436_state_r3_0_2_1_3_1 : CutState := ⟨13,[6152,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_3_1 : frontier 4 1 f2436_state_r3_0_2_1_3_1 = [f2436_state_r3_0_2_1_3_1_0, f2436_state_r3_0_2_1_3_1_1, f2436_state_r3_0_2_1_3_1_2, f2436_state_r3_0_2_1_3_1_3] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_1 : cutEval 4 f2436_state_r3_0_2_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_1]
  simp [f2436_done_r3_0_2_1_3_1_0, f2436_done_r3_0_2_1_3_1_1, f2436_done_r3_0_2_1_3_1_2, f2436_done_r3_0_2_1_3_1_3]
end ShanDenseSearch
