import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_3_0_0_0 : CutState := ⟨13,[9217,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_3_0_0_0 : frontier 4 3 f2436_state_r13_0_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_0 : cutEval 4 f2436_state_r13_0_3_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_0_0_0]
  rfl
def f2436_state_r13_0_3_0_0_1 : CutState := ⟨13,[9218,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,4114]),(false,[162,290]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_3_0_0_1 : frontier 4 1 f2436_state_r13_0_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_1 : cutEval 4 f2436_state_r13_0_3_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_0_0_1]
  rfl
def f2436_state_r13_0_3_0_0_2 : CutState := ⟨13,[9220,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,290,1058,8226]),(false,[]),(false,[140,268,524,2060,4108]),(false,[532,2068]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_3_0_0_2 : frontier 4 5 f2436_state_r13_0_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_2 : cutEval 4 f2436_state_r13_0_3_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_3_0_0_2]
  rfl
def f2436_state_r13_0_3_0_0_3 : CutState := ⟨13,[9224,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_3_0_0_3 : frontier 4 6 f2436_state_r13_0_3_0_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_3 : cutEval 4 f2436_state_r13_0_3_0_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_0_3_0_0_3]
  rfl
def f2436_state_r13_0_3_0_0_4 : CutState := ⟨13,[9248,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,290]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r13_0_3_0_0_4 : frontier 4 2 f2436_state_r13_0_3_0_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_4 : cutEval 4 f2436_state_r13_0_3_0_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_3_0_0_4]
  rfl
def f2436_state_r13_0_3_0_0_5 : CutState := ⟨13,[4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_0_3_0_0_5 : frontier 4 1 f2436_state_r13_0_3_0_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_0_5 : cutEval 4 f2436_state_r13_0_3_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_0_0_5]
  rfl
def f2436_state_r13_0_3_0_0 : CutState := ⟨14,[4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_0_3_0_0 : frontier 4 1 f2436_state_r13_0_3_0_0 = [f2436_state_r13_0_3_0_0_0, f2436_state_r13_0_3_0_0_1, f2436_state_r13_0_3_0_0_2, f2436_state_r13_0_3_0_0_3, f2436_state_r13_0_3_0_0_4, f2436_state_r13_0_3_0_0_5] := by decide +kernel
theorem f2436_done_r13_0_3_0_0 : cutEval 4 f2436_state_r13_0_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_3_0_0]
  simp [f2436_done_r13_0_3_0_0_0, f2436_done_r13_0_3_0_0_1, f2436_done_r13_0_3_0_0_2, f2436_done_r13_0_3_0_0_3, f2436_done_r13_0_3_0_0_4, f2436_done_r13_0_3_0_0_5]
def f2436_state_r13_0_3_0_1 : CutState := ⟨14,[4624,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6148,6152,6176]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r13_0_3_0_1 : frontier 4 3 f2436_state_r13_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_3_0_1 : cutEval 4 f2436_state_r13_0_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_3_0_1]
  rfl
end ShanDenseSearch
