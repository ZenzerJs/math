import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block52
import F2436Rep12Block54
import F2436Rep12Block56
import F2436Rep12Block59
import F2436Rep12Block60
import F2436Rep12Block62
import F2436Rep12Block63
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_1_2_4_3 : CutState := ⟨14,[4616,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r12_1_2_4_3 : frontier 4 3 f2436_state_r12_1_2_4_3 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_3 : cutEval 4 f2436_state_r12_1_2_4_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_1_2_4_3]
  rfl
def f2436_state_r12_1_2_4_4 : CutState := ⟨14,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r12_1_2_4_4 : frontier 4 1 f2436_state_r12_1_2_4_4 = [] := by decide +kernel
theorem f2436_done_r12_1_2_4_4 : cutEval 4 f2436_state_r12_1_2_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_4_4]
  rfl
def f2436_state_r12_1_2_4 : CutState := ⟨15,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r12_1_2_4 : frontier 4 1 f2436_state_r12_1_2_4 = [f2436_state_r12_1_2_4_0, f2436_state_r12_1_2_4_1, f2436_state_r12_1_2_4_2, f2436_state_r12_1_2_4_3, f2436_state_r12_1_2_4_4] := by decide +kernel
theorem f2436_done_r12_1_2_4 : cutEval 4 f2436_state_r12_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_4]
  simp [f2436_done_r12_1_2_4_0, f2436_done_r12_1_2_4_1, f2436_done_r12_1_2_4_2, f2436_done_r12_1_2_4_3, f2436_done_r12_1_2_4_4]
def f2436_state_r12_1_2_5 : CutState := ⟨15,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r12_1_2_5 : frontier 4 1 f2436_state_r12_1_2_5 = [] := by decide +kernel
theorem f2436_done_r12_1_2_5 : cutEval 4 f2436_state_r12_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2_5]
  rfl
def f2436_state_r12_1_2 : CutState := ⟨16,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r12_1_2 : frontier 4 1 f2436_state_r12_1_2 = [f2436_state_r12_1_2_0, f2436_state_r12_1_2_1, f2436_state_r12_1_2_2, f2436_state_r12_1_2_3, f2436_state_r12_1_2_4, f2436_state_r12_1_2_5] := by decide +kernel
theorem f2436_done_r12_1_2 : cutEval 4 f2436_state_r12_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_1_2]
  simp [f2436_done_r12_1_2_0, f2436_done_r12_1_2_1, f2436_done_r12_1_2_2, f2436_done_r12_1_2_3, f2436_done_r12_1_2_4, f2436_done_r12_1_2_5]
def f2436_state_r12_1_3_0 : CutState := ⟨15,[2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4624]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_1_3_0 : frontier 4 4 f2436_state_r12_1_3_0 = [] := by decide +kernel
theorem f2436_done_r12_1_3_0 : cutEval 4 f2436_state_r12_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_1_3_0]
  rfl
def f2436_state_r12_1_3_1 : CutState := ⟨15,[2564,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_1_3_1 : frontier 4 7 f2436_state_r12_1_3_1 = [] := by decide +kernel
theorem f2436_done_r12_1_3_1 : cutEval 4 f2436_state_r12_1_3_1 = false := by
  rw [← frontier_correct 4 7, f2436_children_r12_1_3_1]
  rfl
def f2436_state_r12_1_3_2 : CutState := ⟨15,[2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r12_1_3_2 : frontier 4 7 f2436_state_r12_1_3_2 = [] := by decide +kernel
theorem f2436_done_r12_1_3_2 : cutEval 4 f2436_state_r12_1_3_2 = false := by
  rw [← frontier_correct 4 7, f2436_children_r12_1_3_2]
  rfl
end ShanDenseSearch
