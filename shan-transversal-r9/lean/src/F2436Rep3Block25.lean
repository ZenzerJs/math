import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block23
import F2436Rep3Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_1_1 : CutState := ⟨14,[8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_0_2_1_1 : frontier 4 1 f2436_state_r3_0_2_1_1 = [f2436_state_r3_0_2_1_1_0, f2436_state_r3_0_2_1_1_1, f2436_state_r3_0_2_1_1_2, f2436_state_r3_0_2_1_1_3, f2436_state_r3_0_2_1_1_4] := by decide +kernel
theorem f2436_done_r3_0_2_1_1 : cutEval 4 f2436_state_r3_0_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1]
  simp [f2436_done_r3_0_2_1_1_0, f2436_done_r3_0_2_1_1_1, f2436_done_r3_0_2_1_1_2, f2436_done_r3_0_2_1_1_3, f2436_done_r3_0_2_1_1_4]
def f2436_state_r3_0_2_1_2_0 : CutState := ⟨13,[6148,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140,524,1036]),(false,[148,1044]),(false,[548,1060]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_1_2_0 : frontier 4 1 f2436_state_r3_0_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_0 : cutEval 4 f2436_state_r3_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_0]
  rfl
def f2436_state_r3_0_2_1_2_1_0 : CutState := ⟨12,[10242,6152,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042]),(false,[1058]),(false,[194,322]),(false,[140,524,1036]),(false,[2068]),(false,[]),(false,[2116]),(false,[208,336,2128]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_1_2_1_0 : frontier 4 1 f2436_state_r3_0_2_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_1_0 : cutEval 4 f2436_state_r3_0_2_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_1_0]
  rfl
def f2436_state_r3_0_2_1_2_1_1 : CutState := ⟨12,[10244,6152,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[274,2066]),(false,[8226]),(false,[322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,4116]),(false,[548,1060]),(false,[4164]),(false,[208,336,2128]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_1_2_1_1 : frontier 4 4 f2436_state_r3_0_2_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_1_1 : cutEval 4 f2436_state_r3_0_2_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_2_1_1]
  rfl
def f2436_state_r3_0_2_1_2_1_2 : CutState := ⟨12,[10272,6152,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[274,2066]),(false,[1058]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[2068]),(false,[548,1060]),(false,[2116,4164]),(false,[336,2128]),(false,[])],0,11⟩
theorem f2436_children_r3_0_2_1_2_1_2 : frontier 4 4 f2436_state_r3_0_2_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_1_2 : cutEval 4 f2436_state_r3_0_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_2_1_2]
  rfl
def f2436_state_r3_0_2_1_2_1_3 : CutState := ⟨12,[6152,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,2128]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_1_2_1_3 : frontier 4 1 f2436_state_r3_0_2_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_1_3 : cutEval 4 f2436_state_r3_0_2_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_1_3]
  rfl
def f2436_state_r3_0_2_1_2_1 : CutState := ⟨13,[6152,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,336,2128]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_1_2_1 : frontier 4 1 f2436_state_r3_0_2_1_2_1 = [f2436_state_r3_0_2_1_2_1_0, f2436_state_r3_0_2_1_2_1_1, f2436_state_r3_0_2_1_2_1_2, f2436_state_r3_0_2_1_2_1_3] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_1 : cutEval 4 f2436_state_r3_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_1]
  simp [f2436_done_r3_0_2_1_2_1_0, f2436_done_r3_0_2_1_2_1_1, f2436_done_r3_0_2_1_2_1_2, f2436_done_r3_0_2_1_2_1_3]
def f2436_state_r3_0_2_1_2_2 : CutState := ⟨13,[6160,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042]),(false,[]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_0_2_1_2_2 : frontier 4 1 f2436_state_r3_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_2_2 : cutEval 4 f2436_state_r3_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_2_2]
  rfl
end ShanDenseSearch
