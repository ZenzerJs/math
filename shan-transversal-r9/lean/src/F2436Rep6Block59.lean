import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block58
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_4_2_2_0_0_2 : CutState := ⟨11,[529,10256,6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292]),(false,[324,2116]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r6_1_4_2_2_0_0_2 : frontier 4 1 f2436_state_r6_1_4_2_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0_0_2 : cutEval 4 f2436_state_r6_1_4_2_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_2_0_0_2]
  rfl
def f2436_state_r6_1_4_2_2_0_0_3 : CutState := ⟨11,[1041,10256,6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,2060,4108]),(false,[4116]),(false,[292]),(false,[196,2116,4164]),(false,[592]),(false,[352,8288])],0,10⟩
theorem f2436_children_r6_1_4_2_2_0_0_3 : frontier 4 4 f2436_state_r6_1_4_2_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0_0_3 : cutEval 4 f2436_state_r6_1_4_2_2_0_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_4_2_2_0_0_3]
  rfl
def f2436_state_r6_1_4_2_2_0_0_4 : CutState := ⟨11,[10256,6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592]),(false,[352,8288])],0,11⟩
theorem f2436_children_r6_1_4_2_2_0_0_4 : frontier 4 2 f2436_state_r6_1_4_2_2_0_0_4 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0_0_4 : cutEval 4 f2436_state_r6_1_4_2_2_0_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_1_4_2_2_0_0_4]
  rfl
def f2436_state_r6_1_4_2_2_0_0 : CutState := ⟨12,[10256,6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592]),(false,[352,8288])],0,11⟩
theorem f2436_children_r6_1_4_2_2_0_0 : frontier 4 1 f2436_state_r6_1_4_2_2_0_0 = [f2436_state_r6_1_4_2_2_0_0_0, f2436_state_r6_1_4_2_2_0_0_1, f2436_state_r6_1_4_2_2_0_0_2, f2436_state_r6_1_4_2_2_0_0_3, f2436_state_r6_1_4_2_2_0_0_4] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0_0 : cutEval 4 f2436_state_r6_1_4_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_2_0_0]
  simp [f2436_done_r6_1_4_2_2_0_0_0, f2436_done_r6_1_4_2_2_0_0_1, f2436_done_r6_1_4_2_2_0_0_2, f2436_done_r6_1_4_2_2_0_0_3, f2436_done_r6_1_4_2_2_0_0_4]
def f2436_state_r6_1_4_2_2_0_1 : CutState := ⟨12,[6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r6_1_4_2_2_0_1 : frontier 4 1 f2436_state_r6_1_4_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0_1 : cutEval 4 f2436_state_r6_1_4_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_2_0_1]
  rfl
def f2436_state_r6_1_4_2_2_0 : CutState := ⟨13,[6145,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,529,1041,8209]),(false,[161,289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r6_1_4_2_2_0 : frontier 4 1 f2436_state_r6_1_4_2_2_0 = [f2436_state_r6_1_4_2_2_0_0, f2436_state_r6_1_4_2_2_0_1] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_0 : cutEval 4 f2436_state_r6_1_4_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_2_0]
  simp [f2436_done_r6_1_4_2_2_0_0, f2436_done_r6_1_4_2_2_0_1]
def f2436_state_r6_1_4_2_2_1 : CutState := ⟨13,[6148,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r6_1_4_2_2_1 : frontier 4 1 f2436_state_r6_1_4_2_2_1 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_1 : cutEval 4 f2436_state_r6_1_4_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_4_2_2_1]
  rfl
def f2436_state_r6_1_4_2_2_2 : CutState := ⟨13,[6152,9224,8708,2592,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r6_1_4_2_2_2 : frontier 4 4 f2436_state_r6_1_4_2_2_2 = [] := by decide +kernel
theorem f2436_done_r6_1_4_2_2_2 : cutEval 4 f2436_state_r6_1_4_2_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_4_2_2_2]
  rfl
end ShanDenseSearch
