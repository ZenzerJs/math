import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block21
import F2436Rep3Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_1_0 : CutState := ⟨14,[8705,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r3_0_2_1_0 : frontier 4 1 f2436_state_r3_0_2_1_0 = [f2436_state_r3_0_2_1_0_0, f2436_state_r3_0_2_1_0_1, f2436_state_r3_0_2_1_0_2, f2436_state_r3_0_2_1_0_3, f2436_state_r3_0_2_1_0_4] := by decide +kernel
theorem f2436_done_r3_0_2_1_0 : cutEval 4 f2436_state_r3_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_0]
  simp [f2436_done_r3_0_2_1_0_0, f2436_done_r3_0_2_1_0_1, f2436_done_r3_0_2_1_0_2, f2436_done_r3_0_2_1_0_3, f2436_done_r3_0_2_1_0_4]
def f2436_state_r3_0_2_1_1_0 : CutState := ⟨13,[6148,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[]),(false,[]),(false,[]),(false,[140,1036]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r3_0_2_1_1_0 : frontier 4 1 f2436_state_r3_0_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_0 : cutEval 4 f2436_state_r3_0_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_0]
  rfl
def f2436_state_r3_0_2_1_1_1_0 : CutState := ⟨12,[10242,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042]),(false,[1058]),(false,[]),(false,[140,1036]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_1_1_0 : frontier 4 3 f2436_state_r3_0_2_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_0 : cutEval 4 f2436_state_r3_0_2_1_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_1_1_0]
  rfl
def f2436_state_r3_0_2_1_1_1_1 : CutState := ⟨12,[10256,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[8258]),(false,[140,1036]),(false,[148,1044,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_1_1_1 : frontier 4 5 f2436_state_r3_0_2_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_1 : cutEval 4 f2436_state_r3_0_2_1_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_2_1_1_1_1]
  rfl
def f2436_state_r3_0_2_1_1_1_2_0 : CutState := ⟨11,[145,10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[]),(false,[8258]),(false,[140]),(false,[2068]),(false,[164,4132]),(false,[4164]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_1_1_1_2_0 : frontier 4 2 f2436_state_r3_0_2_1_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_0 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_1_1_1_2_0]
  rfl
def f2436_state_r3_0_2_1_1_1_2_1 : CutState := ⟨11,[529,10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[1034]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[1036]),(false,[2068]),(false,[164,1060]),(false,[2116]),(false,[336,2128]),(false,[224,352])],0,10⟩
theorem f2436_children_r3_0_2_1_1_1_2_1 : frontier 4 4 f2436_state_r3_0_2_1_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_1 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_1_1_2_1]
  rfl
def f2436_state_r3_0_2_1_1_1_2_2 : CutState := ⟨11,[1041,10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,1034]),(false,[8210]),(false,[1058]),(false,[]),(false,[1036]),(false,[2068]),(false,[1060,4132]),(false,[]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_1_1_1_2_2 : frontier 4 1 f2436_state_r3_0_2_1_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_2 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_1_1_2_2]
  rfl
def f2436_state_r3_0_2_1_1_1_2_3 : CutState := ⟨11,[4113,10272,6152,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r3_0_2_1_1_1_2_3 : frontier 4 4 f2436_state_r3_0_2_1_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_1_1_2_3 : cutEval 4 f2436_state_r3_0_2_1_1_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_1_1_2_3]
  rfl
end ShanDenseSearch
