import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block43
import F2436Rep13Block47
import F2436Rep13Block49
import F2436Rep13Block50
import F2436Rep13Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_2_4_2_1 : CutState := ⟨13,[9220,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[162,1058]),(false,[194,578,1090]),(false,[140,2060]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_1_2_4_2_1 : frontier 4 5 f2436_state_r13_1_2_4_2_1 = [] := by decide +kernel
theorem f2436_done_r13_1_2_4_2_1 : cutEval 4 f2436_state_r13_1_2_4_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_1_2_4_2_1]
  rfl
def f2436_state_r13_1_2_4_2_2 : CutState := ⟨13,[4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r13_1_2_4_2_2 : frontier 4 1 f2436_state_r13_1_2_4_2_2 = [] := by decide +kernel
theorem f2436_done_r13_1_2_4_2_2 : cutEval 4 f2436_state_r13_1_2_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_4_2_2]
  rfl
def f2436_state_r13_1_2_4_2 : CutState := ⟨14,[4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(true,[6145,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r13_1_2_4_2 : frontier 4 1 f2436_state_r13_1_2_4_2 = [f2436_state_r13_1_2_4_2_0, f2436_state_r13_1_2_4_2_1, f2436_state_r13_1_2_4_2_2] := by decide +kernel
theorem f2436_done_r13_1_2_4_2 : cutEval 4 f2436_state_r13_1_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_4_2]
  simp [f2436_done_r13_1_2_4_2_0, f2436_done_r13_1_2_4_2_1, f2436_done_r13_1_2_4_2_2]
def f2436_state_r13_1_2_4_3 : CutState := ⟨14,[4616,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r13_1_2_4_3 : frontier 4 6 f2436_state_r13_1_2_4_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_4_3 : cutEval 4 f2436_state_r13_1_2_4_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_1_2_4_3]
  rfl
def f2436_state_r13_1_2_4_4 : CutState := ⟨14,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r13_1_2_4_4 : frontier 4 1 f2436_state_r13_1_2_4_4 = [] := by decide +kernel
theorem f2436_done_r13_1_2_4_4 : cutEval 4 f2436_state_r13_1_2_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_4_4]
  rfl
def f2436_state_r13_1_2_4 : CutState := ⟨15,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r13_1_2_4 : frontier 4 1 f2436_state_r13_1_2_4 = [f2436_state_r13_1_2_4_0, f2436_state_r13_1_2_4_1, f2436_state_r13_1_2_4_2, f2436_state_r13_1_2_4_3, f2436_state_r13_1_2_4_4] := by decide +kernel
theorem f2436_done_r13_1_2_4 : cutEval 4 f2436_state_r13_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_4]
  simp [f2436_done_r13_1_2_4_0, f2436_done_r13_1_2_4_1, f2436_done_r13_1_2_4_2, f2436_done_r13_1_2_4_3, f2436_done_r13_1_2_4_4]
def f2436_state_r13_1_2_5 : CutState := ⟨15,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r13_1_2_5 : frontier 4 1 f2436_state_r13_1_2_5 = [] := by decide +kernel
theorem f2436_done_r13_1_2_5 : cutEval 4 f2436_state_r13_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_5]
  rfl
def f2436_state_r13_1_2 : CutState := ⟨16,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r13_1_2 : frontier 4 1 f2436_state_r13_1_2 = [f2436_state_r13_1_2_0, f2436_state_r13_1_2_1, f2436_state_r13_1_2_2, f2436_state_r13_1_2_3, f2436_state_r13_1_2_4, f2436_state_r13_1_2_5] := by decide +kernel
theorem f2436_done_r13_1_2 : cutEval 4 f2436_state_r13_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2]
  simp [f2436_done_r13_1_2_0, f2436_done_r13_1_2_1, f2436_done_r13_1_2_2, f2436_done_r13_1_2_3, f2436_done_r13_1_2_4, f2436_done_r13_1_2_5]
end ShanDenseSearch
