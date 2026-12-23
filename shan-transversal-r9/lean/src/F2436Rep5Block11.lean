import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_1_0_1_1 : CutState := ⟨13,[9218,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274]),(false,[162,290]),(false,[194,322]),(false,[140,1036,2060,4108]),(false,[532]),(false,[548]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_1_1 : frontier 4 2 f2436_state_r5_0_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_1 : cutEval 4 f2436_state_r5_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_0_1_0_1_1]
  rfl
def f2436_state_r5_0_1_0_1_2 : CutState := ⟨13,[9232,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068]),(false,[548]),(false,[2116,4164]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_1_2 : frontier 4 5 f2436_state_r5_0_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_2 : cutEval 4 f2436_state_r5_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_1_2]
  rfl
def f2436_state_r5_0_1_0_1_3 : CutState := ⟨13,[9248,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532]),(false,[548,2084]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r5_0_1_0_1_3 : frontier 4 5 f2436_state_r5_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_3 : cutEval 4 f2436_state_r5_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_1_3]
  rfl
def f2436_state_r5_0_1_0_1_4 : CutState := ⟨13,[8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r5_0_1_0_1_4 : frontier 4 1 f2436_state_r5_0_1_0_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_4 : cutEval 4 f2436_state_r5_0_1_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_1_4]
  rfl
def f2436_state_r5_0_1_0_1 : CutState := ⟨14,[8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r5_0_1_0_1 : frontier 4 1 f2436_state_r5_0_1_0_1 = [f2436_state_r5_0_1_0_1_0, f2436_state_r5_0_1_0_1_1, f2436_state_r5_0_1_0_1_2, f2436_state_r5_0_1_0_1_3, f2436_state_r5_0_1_0_1_4] := by decide +kernel
theorem f2436_done_r5_0_1_0_1 : cutEval 4 f2436_state_r5_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_1]
  simp [f2436_done_r5_0_1_0_1_0, f2436_done_r5_0_1_0_1_1, f2436_done_r5_0_1_0_1_2, f2436_done_r5_0_1_0_1_3, f2436_done_r5_0_1_0_1_4]
def f2436_state_r5_0_1_0_2_0 : CutState := ⟨13,[9217,8720,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_2_0 : frontier 4 6 f2436_state_r5_0_1_0_2_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_2_0 : cutEval 4 f2436_state_r5_0_1_0_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r5_0_1_0_2_0]
  rfl
def f2436_state_r5_0_1_0_2_1 : CutState := ⟨13,[9218,8720,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274]),(false,[]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_2_1 : frontier 4 1 f2436_state_r5_0_1_0_2_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_2_1 : cutEval 4 f2436_state_r5_0_1_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_2_1]
  rfl
def f2436_state_r5_0_1_0_2_2 : CutState := ⟨13,[9224,8720,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_2_2 : frontier 4 5 f2436_state_r5_0_1_0_2_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_2_2 : cutEval 4 f2436_state_r5_0_1_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_2_2]
  rfl
end ShanDenseSearch
