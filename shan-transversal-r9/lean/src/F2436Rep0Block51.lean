import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block50
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_4_3_2_1 : CutState := ⟨13,[6152,9220,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[322,8258]),(false,[140,268]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_3_2_1 : frontier 4 4 f2436_state_r0_0_4_3_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_2_1 : cutEval 4 f2436_state_r0_0_4_3_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_2_1]
  rfl
def f2436_state_r0_0_4_3_2_2 : CutState := ⟨13,[9220,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_2_2 : frontier 4 1 f2436_state_r0_0_4_3_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_2_2 : cutEval 4 f2436_state_r0_0_4_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_2_2]
  rfl
def f2436_state_r0_0_4_3_2 : CutState := ⟨14,[9220,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,324,2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_2 : frontier 4 1 f2436_state_r0_0_4_3_2 = [f2436_state_r0_0_4_3_2_0, f2436_state_r0_0_4_3_2_1, f2436_state_r0_0_4_3_2_2] := by decide +kernel
theorem f2436_done_r0_0_4_3_2 : cutEval 4 f2436_state_r0_0_4_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_2]
  simp [f2436_done_r0_0_4_3_2_0, f2436_done_r0_0_4_3_2_1, f2436_done_r0_0_4_3_2_2]
def f2436_state_r0_0_4_3_3 : CutState := ⟨14,[9232,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244]),(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,2066]),(false,[162,546,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,548,1060]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_3 : frontier 4 2 f2436_state_r0_0_4_3_3 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_3 : cutEval 4 f2436_state_r0_0_4_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_4_3_3]
  rfl
def f2436_state_r0_0_4_3_4 : CutState := ⟨14,[8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,1120])],3,11⟩
theorem f2436_children_r0_0_4_3_4 : frontier 4 1 f2436_state_r0_0_4_3_4 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_4 : cutEval 4 f2436_state_r0_0_4_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_4]
  rfl
def f2436_state_r0_0_4_3 : CutState := ⟨15,[8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[608,1120])],3,11⟩
theorem f2436_children_r0_0_4_3 : frontier 4 1 f2436_state_r0_0_4_3 = [f2436_state_r0_0_4_3_0, f2436_state_r0_0_4_3_1, f2436_state_r0_0_4_3_2, f2436_state_r0_0_4_3_3, f2436_state_r0_0_4_3_4] := by decide +kernel
theorem f2436_done_r0_0_4_3 : cutEval 4 f2436_state_r0_0_4_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3]
  simp [f2436_done_r0_0_4_3_0, f2436_done_r0_0_4_3_1, f2436_done_r0_0_4_3_2, f2436_done_r0_0_4_3_3, f2436_done_r0_0_4_3_4]
def f2436_state_r0_0_4_4_0_0 : CutState := ⟨13,[6152,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[336,2128]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_4_0_0 : frontier 4 5 f2436_state_r0_0_4_4_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_0 : cutEval 4 f2436_state_r0_0_4_4_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_4_4_0_0]
  rfl
def f2436_state_r0_0_4_4_0_1 : CutState := ⟨13,[6160,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161,545,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042]),(false,[546]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044]),(false,[548]),(false,[196,324,8260]),(false,[208,336,1104]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_4_0_1 : frontier 4 3 f2436_state_r0_0_4_4_0_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_1 : cutEval 4 f2436_state_r0_0_4_4_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_4_4_0_1]
  rfl
end ShanDenseSearch
