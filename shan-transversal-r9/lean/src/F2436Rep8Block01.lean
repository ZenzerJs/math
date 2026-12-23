import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_0_2_0 : CutState := ⟨13,[9217,8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[548]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_0_2_0 : frontier 4 3 f2436_state_r8_0_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_0 : cutEval 4 f2436_state_r8_0_0_0_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_0_2_0]
  rfl
def f2436_state_r8_0_0_0_2_1 : CutState := ⟨13,[9218,8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,274,4114]),(false,[]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_0_2_1 : frontier 4 1 f2436_state_r8_0_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_1 : cutEval 4 f2436_state_r8_0_0_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_2_1]
  rfl
def f2436_state_r8_0_0_0_2_2 : CutState := ⟨13,[9220,8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_0_2_2 : frontier 4 4 f2436_state_r8_0_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_2 : cutEval 4 f2436_state_r8_0_0_0_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_0_2_2]
  rfl
def f2436_state_r8_0_0_0_2_3 : CutState := ⟨13,[9224,8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,4106]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,268,524,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_0_0_2_3 : frontier 4 6 f2436_state_r8_0_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_3 : cutEval 4 f2436_state_r8_0_0_0_2_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_0_0_2_3]
  rfl
def f2436_state_r8_0_0_0_2_4 : CutState := ⟨13,[9248,8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_0_0_2_4 : frontier 4 1 f2436_state_r8_0_0_0_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_4 : cutEval 4 f2436_state_r8_0_0_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_2_4]
  rfl
def f2436_state_r8_0_0_0_2_5 : CutState := ⟨13,[8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_0_0_0_2_5 : frontier 4 1 f2436_state_r8_0_0_0_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_2_5 : cutEval 4 f2436_state_r8_0_0_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_2_5]
  rfl
def f2436_state_r8_0_0_0_2 : CutState := ⟨14,[8720,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r8_0_0_0_2 : frontier 4 1 f2436_state_r8_0_0_0_2 = [f2436_state_r8_0_0_0_2_0, f2436_state_r8_0_0_0_2_1, f2436_state_r8_0_0_0_2_2, f2436_state_r8_0_0_0_2_3, f2436_state_r8_0_0_0_2_4, f2436_state_r8_0_0_0_2_5] := by decide +kernel
theorem f2436_done_r8_0_0_0_2 : cutEval 4 f2436_state_r8_0_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_2]
  simp [f2436_done_r8_0_0_0_2_0, f2436_done_r8_0_0_0_2_1, f2436_done_r8_0_0_0_2_2, f2436_done_r8_0_0_0_2_3, f2436_done_r8_0_0_0_2_4, f2436_done_r8_0_0_0_2_5]
def f2436_state_r8_0_0_0_3_0 : CutState := ⟨13,[9217,8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_0_3_0 : frontier 4 3 f2436_state_r8_0_0_0_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_0 : cutEval 4 f2436_state_r8_0_0_0_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_0_3_0]
  rfl
end ShanDenseSearch
