import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_0_1_3_0 : CutState := ⟨12,[10242,6160,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[276]),(false,[292,2084]),(false,[2116]),(false,[208,336,1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_0_1_3_0 : frontier 4 4 f2436_state_r3_0_2_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_3_0 : cutEval 4 f2436_state_r3_0_2_0_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_1_3_0]
  rfl
def f2436_state_r3_0_2_0_1_3_1 : CutState := ⟨12,[10272,6160,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[8210]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r3_0_2_0_1_3_1 : frontier 4 4 f2436_state_r3_0_2_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_3_1 : cutEval 4 f2436_state_r3_0_2_0_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_1_3_1]
  rfl
def f2436_state_r3_0_2_0_1_3_2 : CutState := ⟨12,[6160,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_1_3_2 : frontier 4 1 f2436_state_r3_0_2_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_3_2 : cutEval 4 f2436_state_r3_0_2_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_1_3_2]
  rfl
def f2436_state_r3_0_2_0_1_3 : CutState := ⟨13,[6160,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_1_3 : frontier 4 1 f2436_state_r3_0_2_0_1_3 = [f2436_state_r3_0_2_0_1_3_0, f2436_state_r3_0_2_0_1_3_1, f2436_state_r3_0_2_0_1_3_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_3 : cutEval 4 f2436_state_r3_0_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_1_3]
  simp [f2436_done_r3_0_2_0_1_3_0, f2436_done_r3_0_2_0_1_3_1, f2436_done_r3_0_2_0_1_3_2]
def f2436_state_r3_0_2_0_1_4_0 : CutState := ⟨12,[10242,6176,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,1058]),(false,[]),(false,[140,1036,2060,4108]),(false,[276,2068]),(false,[292]),(false,[2116]),(false,[336,2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_1_4_0 : frontier 4 4 f2436_state_r3_0_2_0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_4_0 : cutEval 4 f2436_state_r3_0_2_0_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_1_4_0]
  rfl
def f2436_state_r3_0_2_0_1_4_1 : CutState := ⟨12,[10256,6176,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[292]),(false,[196,2116,4164]),(false,[336]),(false,[352,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_1_4_1 : frontier 4 4 f2436_state_r3_0_2_0_1_4_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_4_1 : cutEval 4 f2436_state_r3_0_2_0_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_1_4_1]
  rfl
def f2436_state_r3_0_2_0_1_4_2 : CutState := ⟨12,[6176,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_0_1_4_2 : frontier 4 1 f2436_state_r3_0_2_0_1_4_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_4_2 : cutEval 4 f2436_state_r3_0_2_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_1_4_2]
  rfl
def f2436_state_r3_0_2_0_1_4 : CutState := ⟨13,[6176,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_0_1_4 : frontier 4 1 f2436_state_r3_0_2_0_1_4 = [f2436_state_r3_0_2_0_1_4_0, f2436_state_r3_0_2_0_1_4_1, f2436_state_r3_0_2_0_1_4_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_1_4 : cutEval 4 f2436_state_r3_0_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_1_4]
  simp [f2436_done_r3_0_2_0_1_4_0, f2436_done_r3_0_2_0_1_4_1, f2436_done_r3_0_2_0_1_4_2]
end ShanDenseSearch
