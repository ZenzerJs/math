import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_0_1_3 : CutState := ⟨13,[9232,8708,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_1_3 : frontier 4 1 f2436_state_r7_0_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_1_3 : cutEval 4 f2436_state_r7_0_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_1_3]
  rfl
def f2436_state_r7_0_4_0_1_4 : CutState := ⟨13,[8708,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_0_1_4 : frontier 4 1 f2436_state_r7_0_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_1_4 : cutEval 4 f2436_state_r7_0_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_1_4]
  rfl
def f2436_state_r7_0_4_0_1 : CutState := ⟨14,[8708,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_0_1 : frontier 4 1 f2436_state_r7_0_4_0_1 = [f2436_state_r7_0_4_0_1_0, f2436_state_r7_0_4_0_1_1, f2436_state_r7_0_4_0_1_2, f2436_state_r7_0_4_0_1_3, f2436_state_r7_0_4_0_1_4] := by decide +kernel
theorem f2436_done_r7_0_4_0_1 : cutEval 4 f2436_state_r7_0_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_1]
  simp [f2436_done_r7_0_4_0_1_0, f2436_done_r7_0_4_0_1_1, f2436_done_r7_0_4_0_1_2, f2436_done_r7_0_4_0_1_3, f2436_done_r7_0_4_0_1_4]
def f2436_state_r7_0_4_0_2_0 : CutState := ⟨13,[9217,8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_2_0 : frontier 4 2 f2436_state_r7_0_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_2_0 : cutEval 4 f2436_state_r7_0_4_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_0_2_0]
  rfl
def f2436_state_r7_0_4_0_2_1 : CutState := ⟨13,[9218,8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274]),(false,[162,4130]),(false,[194,322,4162]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_2_1 : frontier 4 1 f2436_state_r7_0_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_2_1 : cutEval 4 f2436_state_r7_0_4_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_2_1]
  rfl
def f2436_state_r7_0_4_0_2_2 : CutState := ⟨13,[9220,8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[548,2084]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_2_2 : frontier 4 5 f2436_state_r7_0_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_2_2 : cutEval 4 f2436_state_r7_0_4_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_4_0_2_2]
  rfl
def f2436_state_r7_0_4_0_2_3 : CutState := ⟨13,[9232,8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_2_3 : frontier 4 2 f2436_state_r7_0_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_2_3 : cutEval 4 f2436_state_r7_0_4_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_0_2_3]
  rfl
def f2436_state_r7_0_4_0_2_4 : CutState := ⟨13,[8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r7_0_4_0_2_4 : frontier 4 1 f2436_state_r7_0_4_0_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_2_4 : cutEval 4 f2436_state_r7_0_4_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_2_4]
  rfl
end ShanDenseSearch
