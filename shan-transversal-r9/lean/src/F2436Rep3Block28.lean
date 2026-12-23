import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_1_3_2_0 : CutState := ⟨12,[10242,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034]),(false,[1042]),(false,[162,290]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[2084]),(false,[2116]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_2_0 : frontier 4 4 f2436_state_r3_0_2_1_3_2_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_0 : cutEval 4 f2436_state_r3_0_2_1_3_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_1_3_2_0]
  rfl
def f2436_state_r3_0_2_1_3_2_1_0 : CutState := ⟨11,[145,10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138,1034]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,4132]),(false,[4164]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_1_3_2_1_0 : frontier 4 3 f2436_state_r3_0_2_1_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1_0 : cutEval 4 f2436_state_r3_0_2_1_3_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_3_2_1_0]
  rfl
def f2436_state_r3_0_2_1_3_2_1_1 : CutState := ⟨11,[529,10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[1034,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036,4108]),(false,[1044]),(false,[164]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r3_0_2_1_3_2_1_1 : frontier 4 3 f2436_state_r3_0_2_1_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1_1 : cutEval 4 f2436_state_r3_0_2_1_3_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_3_2_1_1]
  rfl
def f2436_state_r3_0_2_1_3_2_1_2 : CutState := ⟨11,[1041,10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036,4108]),(false,[532]),(false,[4132]),(false,[4164]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_1_3_2_1_2 : frontier 4 3 f2436_state_r3_0_2_1_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1_2 : cutEval 4 f2436_state_r3_0_2_1_3_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_3_2_1_2]
  rfl
def f2436_state_r3_0_2_1_3_2_1_3 : CutState := ⟨11,[8209,10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,4132]),(false,[4164]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r3_0_2_1_3_2_1_3 : frontier 4 3 f2436_state_r3_0_2_1_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1_3 : cutEval 4 f2436_state_r3_0_2_1_3_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_3_2_1_3]
  rfl
def f2436_state_r3_0_2_1_3_2_1_4 : CutState := ⟨11,[10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,4132]),(false,[4164]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_2_1_4 : frontier 4 3 f2436_state_r3_0_2_1_3_2_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1_4 : cutEval 4 f2436_state_r3_0_2_1_3_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_1_3_2_1_4]
  rfl
def f2436_state_r3_0_2_1_3_2_1 : CutState := ⟨12,[10244,6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[290,2082]),(false,[322,2114,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,4132]),(false,[4164]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_1_3_2_1 : frontier 4 1 f2436_state_r3_0_2_1_3_2_1 = [f2436_state_r3_0_2_1_3_2_1_0, f2436_state_r3_0_2_1_3_2_1_1, f2436_state_r3_0_2_1_3_2_1_2, f2436_state_r3_0_2_1_3_2_1_3, f2436_state_r3_0_2_1_3_2_1_4] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_1 : cutEval 4 f2436_state_r3_0_2_1_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_2_1]
  simp [f2436_done_r3_0_2_1_3_2_1_0, f2436_done_r3_0_2_1_3_2_1_1, f2436_done_r3_0_2_1_3_2_1_2, f2436_done_r3_0_2_1_3_2_1_3, f2436_done_r3_0_2_1_3_2_1_4]
def f2436_state_r3_0_2_1_3_2_2 : CutState := ⟨12,[6160,8736,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[162,290,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_1_3_2_2 : frontier 4 1 f2436_state_r3_0_2_1_3_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_1_3_2_2 : cutEval 4 f2436_state_r3_0_2_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_1_3_2_2]
  rfl
end ShanDenseSearch
