import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block49
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_3_1_2 : CutState := ⟨14,[8708,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042]),(false,[]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164]),(false,[208,1104,2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_0_3_1_2 : frontier 4 2 f2436_state_r3_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_3_1_2 : cutEval 4 f2436_state_r3_0_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_3_1_2]
  rfl
def f2436_state_r3_0_3_1_3 : CutState := ⟨14,[8712,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[])],2,11⟩
theorem f2436_children_r3_0_3_1_3 : frontier 4 2 f2436_state_r3_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_3_1_3 : cutEval 4 f2436_state_r3_0_3_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_3_1_3]
  rfl
def f2436_state_r3_0_3_1_4 : CutState := ⟨14,[8736,4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_0_3_1_4 : frontier 4 2 f2436_state_r3_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_3_1_4 : cutEval 4 f2436_state_r3_0_3_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_3_1_4]
  rfl
def f2436_state_r3_0_3_1_5 : CutState := ⟨14,[4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],3,11⟩
theorem f2436_children_r3_0_3_1_5 : frontier 4 1 f2436_state_r3_0_3_1_5 = [] := by decide +kernel
theorem f2436_done_r3_0_3_1_5 : cutEval 4 f2436_state_r3_0_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_3_1_5]
  rfl
def f2436_state_r3_0_3_1 : CutState := ⟨15,[4624,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],3,11⟩
theorem f2436_children_r3_0_3_1 : frontier 4 1 f2436_state_r3_0_3_1 = [f2436_state_r3_0_3_1_0, f2436_state_r3_0_3_1_1, f2436_state_r3_0_3_1_2, f2436_state_r3_0_3_1_3, f2436_state_r3_0_3_1_4, f2436_state_r3_0_3_1_5] := by decide +kernel
theorem f2436_done_r3_0_3_1 : cutEval 4 f2436_state_r3_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_3_1]
  simp [f2436_done_r3_0_3_1_0, f2436_done_r3_0_3_1_1, f2436_done_r3_0_3_1_2, f2436_done_r3_0_3_1_3, f2436_done_r3_0_3_1_4, f2436_done_r3_0_3_1_5]
def f2436_state_r3_0_3_2 : CutState := ⟨15,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r3_0_3_2 : frontier 4 1 f2436_state_r3_0_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_3_2 : cutEval 4 f2436_state_r3_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_3_2]
  rfl
def f2436_state_r3_0_3 : CutState := ⟨16,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r3_0_3 : frontier 4 1 f2436_state_r3_0_3 = [f2436_state_r3_0_3_0, f2436_state_r3_0_3_1, f2436_state_r3_0_3_2] := by decide +kernel
theorem f2436_done_r3_0_3 : cutEval 4 f2436_state_r3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_3]
  simp [f2436_done_r3_0_3_0, f2436_done_r3_0_3_1, f2436_done_r3_0_3_2]
def f2436_state_r3_0_4_0_0_0 : CutState := ⟨13,[6146,8706,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034]),(false,[146,274,1042]),(false,[162,1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_0_0 : frontier 4 1 f2436_state_r3_0_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_0_0 : cutEval 4 f2436_state_r3_0_4_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_0_0]
  rfl
end ShanDenseSearch
