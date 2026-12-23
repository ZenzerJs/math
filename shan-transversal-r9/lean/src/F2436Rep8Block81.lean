import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_0_1_0 : CutState := ⟨13,[9217,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_1_0 : frontier 4 3 f2436_state_r8_0_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_0 : cutEval 4 f2436_state_r8_0_4_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_4_0_1_0]
  rfl
def f2436_state_r8_0_4_0_1_1 : CutState := ⟨13,[9218,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,1060]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_1_1 : frontier 4 1 f2436_state_r8_0_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_1 : cutEval 4 f2436_state_r8_0_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_1_1]
  rfl
def f2436_state_r8_0_4_0_1_2_0 : CutState := ⟨12,[10242,9224,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,4106]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,2060,4108]),(false,[2068]),(false,[292]),(false,[2116]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r8_0_4_0_1_2_0 : frontier 4 4 f2436_state_r8_0_4_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_2_0 : cutEval 4 f2436_state_r8_0_4_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_4_0_1_2_0]
  rfl
def f2436_state_r8_0_4_0_1_2_1 : CutState := ⟨12,[10256,9224,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[8226]),(false,[]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292]),(false,[196,2116,4164]),(false,[592]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_0_4_0_1_2_1 : frontier 4 4 f2436_state_r8_0_4_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_2_1 : cutEval 4 f2436_state_r8_0_4_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_4_0_1_2_1]
  rfl
def f2436_state_r8_0_4_0_1_2_2 : CutState := ⟨12,[9224,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_1_2_2 : frontier 4 1 f2436_state_r8_0_4_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_2_2 : cutEval 4 f2436_state_r8_0_4_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_1_2_2]
  rfl
def f2436_state_r8_0_4_0_1_2 : CutState := ⟨13,[9224,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_1_2 : frontier 4 1 f2436_state_r8_0_4_0_1_2 = [f2436_state_r8_0_4_0_1_2_0, f2436_state_r8_0_4_0_1_2_1, f2436_state_r8_0_4_0_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_2 : cutEval 4 f2436_state_r8_0_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_1_2]
  simp [f2436_done_r8_0_4_0_1_2_0, f2436_done_r8_0_4_0_1_2_1, f2436_done_r8_0_4_0_1_2_2]
def f2436_state_r8_0_4_0_1_3 : CutState := ⟨13,[9232,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_1_3 : frontier 4 6 f2436_state_r8_0_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_3 : cutEval 4 f2436_state_r8_0_4_0_1_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_4_0_1_3]
  rfl
def f2436_state_r8_0_4_0_1_4 : CutState := ⟨13,[9248,8708,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,352,4192])],1,11⟩
theorem f2436_children_r8_0_4_0_1_4 : frontier 4 1 f2436_state_r8_0_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_1_4 : cutEval 4 f2436_state_r8_0_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_1_4]
  rfl
end ShanDenseSearch
