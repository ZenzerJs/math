import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block43
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_2_0_2_2 : CutState := ⟨13,[8720,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r10_1_2_0_2_2 : frontier 4 2 f2436_state_r10_1_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_2 : cutEval 4 f2436_state_r10_1_2_0_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_2_0_2_2]
  rfl
def f2436_state_r10_1_2_0_2_3 : CutState := ⟨13,[8736,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r10_1_2_0_2_3 : frontier 4 2 f2436_state_r10_1_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_3 : cutEval 4 f2436_state_r10_1_2_0_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_2_0_2_3]
  rfl
def f2436_state_r10_1_2_0_2_4 : CutState := ⟨13,[4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r10_1_2_0_2_4 : frontier 4 1 f2436_state_r10_1_2_0_2_4 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_4 : cutEval 4 f2436_state_r10_1_2_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_2_4]
  rfl
def f2436_state_r10_1_2_0_2 : CutState := ⟨14,[4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r10_1_2_0_2 : frontier 4 1 f2436_state_r10_1_2_0_2 = [f2436_state_r10_1_2_0_2_0, f2436_state_r10_1_2_0_2_1, f2436_state_r10_1_2_0_2_2, f2436_state_r10_1_2_0_2_3, f2436_state_r10_1_2_0_2_4] := by decide +kernel
theorem f2436_done_r10_1_2_0_2 : cutEval 4 f2436_state_r10_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_2]
  simp [f2436_done_r10_1_2_0_2_0, f2436_done_r10_1_2_0_2_1, f2436_done_r10_1_2_0_2_2, f2436_done_r10_1_2_0_2_3, f2436_done_r10_1_2_0_2_4]
def f2436_state_r10_1_2_0_3 : CutState := ⟨14,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_1_2_0_3 : frontier 4 1 f2436_state_r10_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_3 : cutEval 4 f2436_state_r10_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_3]
  rfl
def f2436_state_r10_1_2_0 : CutState := ⟨15,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_1_2_0 : frontier 4 1 f2436_state_r10_1_2_0 = [f2436_state_r10_1_2_0_0, f2436_state_r10_1_2_0_1, f2436_state_r10_1_2_0_2, f2436_state_r10_1_2_0_3] := by decide +kernel
theorem f2436_done_r10_1_2_0 : cutEval 4 f2436_state_r10_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0]
  simp [f2436_done_r10_1_2_0_0, f2436_done_r10_1_2_0_1, f2436_done_r10_1_2_0_2, f2436_done_r10_1_2_0_3]
def f2436_state_r10_1_2_1_0 : CutState := ⟨14,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r10_1_2_1_0 : frontier 4 3 f2436_state_r10_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_2_1_0 : cutEval 4 f2436_state_r10_1_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_2_1_0]
  rfl
def f2436_state_r10_1_2_1_1 : CutState := ⟨14,[4610,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[]),(false,[]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r10_1_2_1_1 : frontier 4 1 f2436_state_r10_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_2_1_1 : cutEval 4 f2436_state_r10_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_1_1]
  rfl
end ShanDenseSearch
