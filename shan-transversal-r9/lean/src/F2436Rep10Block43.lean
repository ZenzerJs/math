import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block42
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_2_0_0_3 : CutState := ⟨13,[4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r10_1_2_0_0_3 : frontier 4 1 f2436_state_r10_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_0_3 : cutEval 4 f2436_state_r10_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_0_3]
  rfl
def f2436_state_r10_1_2_0_0 : CutState := ⟨14,[4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r10_1_2_0_0 : frontier 4 1 f2436_state_r10_1_2_0_0 = [f2436_state_r10_1_2_0_0_0, f2436_state_r10_1_2_0_0_1, f2436_state_r10_1_2_0_0_2, f2436_state_r10_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r10_1_2_0_0 : cutEval 4 f2436_state_r10_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_0]
  simp [f2436_done_r10_1_2_0_0_0, f2436_done_r10_1_2_0_0_1, f2436_done_r10_1_2_0_0_2, f2436_done_r10_1_2_0_0_3]
def f2436_state_r10_1_2_0_1 : CutState := ⟨14,[4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r10_1_2_0_1 : frontier 4 3 f2436_state_r10_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_1 : cutEval 4 f2436_state_r10_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r10_1_2_0_1]
  rfl
def f2436_state_r10_1_2_0_2_0 : CutState := ⟨13,[8706,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r10_1_2_0_2_0 : frontier 4 2 f2436_state_r10_1_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_0 : cutEval 4 f2436_state_r10_1_2_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_2_0_2_0]
  rfl
def f2436_state_r10_1_2_0_2_1_0 : CutState := ⟨12,[10256,8708,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r10_1_2_0_2_1_0 : frontier 4 4 f2436_state_r10_1_2_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_1_0 : cutEval 4 f2436_state_r10_1_2_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_2_0_2_1_0]
  rfl
def f2436_state_r10_1_2_0_2_1_1 : CutState := ⟨12,[10272,8708,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[546,1058]),(false,[578]),(false,[140,1036,2060]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r10_1_2_0_2_1_1 : frontier 4 4 f2436_state_r10_1_2_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_1_1 : cutEval 4 f2436_state_r10_1_2_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_2_0_2_1_1]
  rfl
def f2436_state_r10_1_2_0_2_1_2 : CutState := ⟨12,[8708,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r10_1_2_0_2_1_2 : frontier 4 1 f2436_state_r10_1_2_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_1_2 : cutEval 4 f2436_state_r10_1_2_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_2_1_2]
  rfl
def f2436_state_r10_1_2_0_2_1 : CutState := ⟨13,[8708,4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r10_1_2_0_2_1 : frontier 4 1 f2436_state_r10_1_2_0_2_1 = [f2436_state_r10_1_2_0_2_1_0, f2436_state_r10_1_2_0_2_1_1, f2436_state_r10_1_2_0_2_1_2] := by decide +kernel
theorem f2436_done_r10_1_2_0_2_1 : cutEval 4 f2436_state_r10_1_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_2_0_2_1]
  simp [f2436_done_r10_1_2_0_2_1_0, f2436_done_r10_1_2_0_2_1_1, f2436_done_r10_1_2_0_2_1_2]
end ShanDenseSearch
