import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block45
import F2436Rep14Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_2 : CutState := ⟨15,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r14_1_2_2 : frontier 4 1 f2436_state_r14_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_2 : cutEval 4 f2436_state_r14_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_2]
  rfl
def f2436_state_r14_1_2 : CutState := ⟨16,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r14_1_2 : frontier 4 1 f2436_state_r14_1_2 = [f2436_state_r14_1_2_0, f2436_state_r14_1_2_1, f2436_state_r14_1_2_2] := by decide +kernel
theorem f2436_done_r14_1_2 : cutEval 4 f2436_state_r14_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2]
  simp [f2436_done_r14_1_2_0, f2436_done_r14_1_2_1, f2436_done_r14_1_2_2]
def f2436_state_r14_1_3_0 : CutState := ⟨15,[1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8708,8712,8736]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r14_1_3_0 : frontier 4 4 f2436_state_r14_1_3_0 = [] := by decide +kernel
theorem f2436_done_r14_1_3_0 : cutEval 4 f2436_state_r14_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_3_0]
  rfl
def f2436_state_r14_1_3_1_0_0 : CutState := ⟨13,[8706,4609,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[8228]),(false,[]),(false,[208,592,1104,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_1_3_1_0_0 : frontier 4 1 f2436_state_r14_1_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r14_1_3_1_0_0 : cutEval 4 f2436_state_r14_1_3_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_3_1_0_0]
  rfl
def f2436_state_r14_1_3_1_0_1 : CutState := ⟨13,[8708,4609,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_1_3_1_0_1 : frontier 4 5 f2436_state_r14_1_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r14_1_3_1_0_1 : cutEval 4 f2436_state_r14_1_3_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_1_3_1_0_1]
  rfl
def f2436_state_r14_1_3_1_0_2 : CutState := ⟨13,[8736,4609,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248]),(false,[145,1041,2065]),(false,[161,289,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[1120])],1,11⟩
theorem f2436_children_r14_1_3_1_0_2 : frontier 4 2 f2436_state_r14_1_3_1_0_2 = [] := by decide +kernel
theorem f2436_done_r14_1_3_1_0_2 : cutEval 4 f2436_state_r14_1_3_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_3_1_0_2]
  rfl
def f2436_state_r14_1_3_1_0_3 : CutState := ⟨13,[4609,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r14_1_3_1_0_3 : frontier 4 1 f2436_state_r14_1_3_1_0_3 = [] := by decide +kernel
theorem f2436_done_r14_1_3_1_0_3 : cutEval 4 f2436_state_r14_1_3_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_3_1_0_3]
  rfl
def f2436_state_r14_1_3_1_0 : CutState := ⟨14,[4609,1544,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r14_1_3_1_0 : frontier 4 1 f2436_state_r14_1_3_1_0 = [f2436_state_r14_1_3_1_0_0, f2436_state_r14_1_3_1_0_1, f2436_state_r14_1_3_1_0_2, f2436_state_r14_1_3_1_0_3] := by decide +kernel
theorem f2436_done_r14_1_3_1_0 : cutEval 4 f2436_state_r14_1_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_3_1_0]
  simp [f2436_done_r14_1_3_1_0_0, f2436_done_r14_1_3_1_0_1, f2436_done_r14_1_3_1_0_2, f2436_done_r14_1_3_1_0_3]
end ShanDenseSearch
