import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_3_4_0_0_0 : CutState := ⟨12,[10244,6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[]),(false,[290,8226]),(false,[]),(false,[140,268,524,1036,4108]),(false,[532,4116]),(false,[292]),(false,[196,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r12_0_3_4_0_0_0 : frontier 4 1 f2436_state_r12_0_3_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_0 : cutEval 4 f2436_state_r12_0_3_4_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_0_0]
  rfl
def f2436_state_r12_0_3_4_0_0_1_0 : CutState := ⟨11,[145,10248,6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266,522,1034]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r12_0_3_4_0_0_1_0 : frontier 4 4 f2436_state_r12_0_3_4_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_1_0 : cutEval 4 f2436_state_r12_0_3_4_0_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_0_1_0]
  rfl
def f2436_state_r12_0_3_4_0_0_1_1 : CutState := ⟨11,[1041,10248,6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,524,1036,4108]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116]),(false,[2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_3_4_0_0_1_1 : frontier 4 4 f2436_state_r12_0_3_4_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_1_1 : cutEval 4 f2436_state_r12_0_3_4_0_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_0_1_1]
  rfl
def f2436_state_r12_0_3_4_0_0_1_2 : CutState := ⟨11,[10248,6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522,1034]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r12_0_3_4_0_0_1_2 : frontier 4 3 f2436_state_r12_0_3_4_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_1_2 : cutEval 4 f2436_state_r12_0_3_4_0_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_3_4_0_0_1_2]
  rfl
def f2436_state_r12_0_3_4_0_0_1 : CutState := ⟨12,[10248,6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r12_0_3_4_0_0_1 : frontier 4 1 f2436_state_r12_0_3_4_0_0_1 = [f2436_state_r12_0_3_4_0_0_1_0, f2436_state_r12_0_3_4_0_0_1_1, f2436_state_r12_0_3_4_0_0_1_2] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_1 : cutEval 4 f2436_state_r12_0_3_4_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_0_1]
  simp [f2436_done_r12_0_3_4_0_0_1_0, f2436_done_r12_0_3_4_0_0_1_1, f2436_done_r12_0_3_4_0_0_1_2]
def f2436_state_r12_0_3_4_0_0_2 : CutState := ⟨12,[6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_3_4_0_0_2 : frontier 4 1 f2436_state_r12_0_3_4_0_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0_2 : cutEval 4 f2436_state_r12_0_3_4_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_0_2]
  rfl
def f2436_state_r12_0_3_4_0_0 : CutState := ⟨13,[6146,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[530]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_3_4_0_0 : frontier 4 1 f2436_state_r12_0_3_4_0_0 = [f2436_state_r12_0_3_4_0_0_0, f2436_state_r12_0_3_4_0_0_1, f2436_state_r12_0_3_4_0_0_2] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_0 : cutEval 4 f2436_state_r12_0_3_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_0]
  simp [f2436_done_r12_0_3_4_0_0_0, f2436_done_r12_0_3_4_0_0_1, f2436_done_r12_0_3_4_0_0_2]
def f2436_state_r12_0_3_4_0_1_0 : CutState := ⟨12,[10242,6148,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,4106]),(false,[530,4114]),(false,[290]),(false,[194,4162]),(false,[140,268,524,1036,8204]),(false,[]),(false,[292,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r12_0_3_4_0_1_0 : frontier 4 1 f2436_state_r12_0_3_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_1_0 : cutEval 4 f2436_state_r12_0_3_4_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_1_0]
  rfl
end ShanDenseSearch
