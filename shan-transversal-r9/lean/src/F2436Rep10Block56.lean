import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block44
import F2436Rep10Block45
import F2436Rep10Block51
import F2436Rep10Block53
import F2436Rep10Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_2_5 : CutState := ⟨15,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r10_1_2_5 : frontier 4 1 f2436_state_r10_1_2_5 = [] := by decide +kernel
theorem f2436_done_r10_1_2_5 : cutEval 4 f2436_state_r10_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_5]
  rfl
def f2436_state_r10_1_2 : CutState := ⟨16,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r10_1_2 : frontier 4 1 f2436_state_r10_1_2 = [f2436_state_r10_1_2_0, f2436_state_r10_1_2_1, f2436_state_r10_1_2_2, f2436_state_r10_1_2_3, f2436_state_r10_1_2_4, f2436_state_r10_1_2_5] := by decide +kernel
theorem f2436_done_r10_1_2 : cutEval 4 f2436_state_r10_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2]
  simp [f2436_done_r10_1_2_0, f2436_done_r10_1_2_1, f2436_done_r10_1_2_2, f2436_done_r10_1_2_3, f2436_done_r10_1_2_4, f2436_done_r10_1_2_5]
def f2436_state_r10_1_3_0 : CutState := ⟨15,[2561,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4624]),(true,[8706,8708,8712,8736]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_1_3_0 : frontier 4 3 f2436_state_r10_1_3_0 = [] := by decide +kernel
theorem f2436_done_r10_1_3_0 : cutEval 4 f2436_state_r10_1_3_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_3_0]
  rfl
def f2436_state_r10_1_3_1 : CutState := ⟨15,[2564,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8712,8736]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_1_3_1 : frontier 4 4 f2436_state_r10_1_3_1 = [] := by decide +kernel
theorem f2436_done_r10_1_3_1 : cutEval 4 f2436_state_r10_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_3_1]
  rfl
def f2436_state_r10_1_3_2 : CutState := ⟨15,[2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8736]),(true,[10241,10244,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r10_1_3_2 : frontier 4 7 f2436_state_r10_1_3_2 = [] := by decide +kernel
theorem f2436_done_r10_1_3_2 : cutEval 4 f2436_state_r10_1_3_2 = false := by
  rw [← frontier_correct 4 7, f2436_children_r10_1_3_2]
  rfl
def f2436_state_r10_1_3_3 : CutState := ⟨15,[2576,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[10241,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r10_1_3_3 : frontier 4 4 f2436_state_r10_1_3_3 = [] := by decide +kernel
theorem f2436_done_r10_1_3_3 : cutEval 4 f2436_state_r10_1_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_3_3]
  rfl
def f2436_state_r10_1_3_4_0_0 : CutState := ⟨13,[8706,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r10_1_3_4_0_0 : frontier 4 1 f2436_state_r10_1_3_4_0_0 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_0 : cutEval 4 f2436_state_r10_1_3_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_3_4_0_0]
  rfl
def f2436_state_r10_1_3_4_0_1_0 : CutState := ⟨12,[10241,8708,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,289,1057]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[2116]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r10_1_3_4_0_1_0 : frontier 4 4 f2436_state_r10_1_3_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_3_4_0_1_0 : cutEval 4 f2436_state_r10_1_3_4_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_3_4_0_1_0]
  rfl
end ShanDenseSearch
