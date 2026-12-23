import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_1_1_1_2_4 : CutState := ⟨11,[8209,10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[]),(false,[]),(false,[8258]),(false,[140,1036]),(false,[2068]),(false,[164,4132]),(false,[2116,4164]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_1_1_1_2_4 : frontier 4 1 f2436_state_r3_0_2_1_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_4 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_1_2_4]
  rfl
def f2436_state_r3_0_2_1_1_1_2_5 : CutState := ⟨11,[10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,1036]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_1_1_1_2_5 : frontier 4 3 f2436_state_r3_0_2_1_1_1_2_5 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_5 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_1_1_2_5]
  rfl
def f2436_state_r3_0_2_1_1_1_2 : CutState := ⟨12,[10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,1036]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r3_0_2_1_1_1_2 : frontier 4 1 f2436_state_r3_0_2_1_1_1_2 = [f2436_state_r3_0_2_1_1_1_2_0, f2436_state_r3_0_2_1_1_1_2_1, f2436_state_r3_0_2_1_1_1_2_2, f2436_state_r3_0_2_1_1_1_2_3, f2436_state_r3_0_2_1_1_1_2_4, f2436_state_r3_0_2_1_1_1_2_5] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2 : cutEval 4 f2436_state_r3_0_2_1_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_1_2]
  simp [f2436_done_r3_0_2_1_1_1_2_0, f2436_done_r3_0_2_1_1_1_2_1, f2436_done_r3_0_2_1_1_1_2_2, f2436_done_r3_0_2_1_1_1_2_3, f2436_done_r3_0_2_1_1_1_2_4, f2436_done_r3_0_2_1_1_1_2_5]
def f2436_state_r3_0_2_1_1_1_3 : CutState := ⟨12,[6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_1_1_3 : frontier 4 1 f2436_state_r3_0_2_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_3 : cutEval 4 f2436_state_r3_0_2_1_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_1_3]
  rfl
def f2436_state_r3_0_2_1_1_1 : CutState := ⟨13,[6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_1_1 : frontier 4 1 f2436_state_r3_0_2_1_1_1 = [f2436_state_r3_0_2_1_1_1_0, f2436_state_r3_0_2_1_1_1_1, f2436_state_r3_0_2_1_1_1_2, f2436_state_r3_0_2_1_1_1_3] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1 : cutEval 4 f2436_state_r3_0_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_1]
  simp [f2436_done_r3_0_2_1_1_1_0, f2436_done_r3_0_2_1_1_1_1, f2436_done_r3_0_2_1_1_1_2, f2436_done_r3_0_2_1_1_1_3]
def f2436_state_r3_0_2_1_1_2 : CutState := ⟨13,[6160,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_1_2 : frontier 4 2 f2436_state_r3_0_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_2 : cutEval 4 f2436_state_r3_0_2_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_1_1_2]
  rfl
def f2436_state_r3_0_2_1_1_3 : CutState := ⟨13,[6176,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,1034,2058]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,1060]),(false,[2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_1_1_3 : frontier 4 2 f2436_state_r3_0_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_3 : cutEval 4 f2436_state_r3_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_1_1_3]
  rfl
def f2436_state_r3_0_2_1_1_4 : CutState := ⟨13,[8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_0_2_1_1_4 : frontier 4 1 f2436_state_r3_0_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_4 : cutEval 4 f2436_state_r3_0_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_4]
  rfl
end ShanDenseSearch
