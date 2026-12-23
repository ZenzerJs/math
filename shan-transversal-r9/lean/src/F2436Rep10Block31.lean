import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_1_0_0_0_0 : CutState := ⟨13,[8706,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_0_0_0 : frontier 4 1 f2436_state_r10_1_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_0 : cutEval 4 f2436_state_r10_1_0_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_0_0_0]
  rfl
def f2436_state_r10_1_0_0_0_1_0 : CutState := ⟨12,[10248,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_0_0_0_1_0 : frontier 4 4 f2436_state_r10_1_0_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_1_0 : cutEval 4 f2436_state_r10_1_0_0_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_1_0_0_0_1_0]
  rfl
def f2436_state_r10_1_0_0_0_1_1 : CutState := ⟨12,[10256,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,1042]),(false,[8226]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116]),(false,[208,592,1104,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r10_1_0_0_0_1_1 : frontier 4 5 f2436_state_r10_1_0_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_1_1 : cutEval 4 f2436_state_r10_1_0_0_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_1_0_0_0_1_1]
  rfl
def f2436_state_r10_1_0_0_0_1_2 : CutState := ⟨12,[10272,8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116]),(false,[2128]),(false,[224,608,1120,4192])],0,11⟩
theorem f2436_children_r10_1_0_0_0_1_2 : frontier 4 5 f2436_state_r10_1_0_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_1_2 : cutEval 4 f2436_state_r10_1_0_0_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_1_0_0_0_1_2]
  rfl
def f2436_state_r10_1_0_0_0_1_3 : CutState := ⟨12,[8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_0_0_1_3 : frontier 4 1 f2436_state_r10_1_0_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_1_3 : cutEval 4 f2436_state_r10_1_0_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_0_0_1_3]
  rfl
def f2436_state_r10_1_0_0_0_1 : CutState := ⟨13,[8708,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_0_0_1 : frontier 4 1 f2436_state_r10_1_0_0_0_1 = [f2436_state_r10_1_0_0_0_1_0, f2436_state_r10_1_0_0_0_1_1, f2436_state_r10_1_0_0_0_1_2, f2436_state_r10_1_0_0_0_1_3] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_1 : cutEval 4 f2436_state_r10_1_0_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_1_0_0_0_1]
  simp [f2436_done_r10_1_0_0_0_1_0, f2436_done_r10_1_0_0_0_1_1, f2436_done_r10_1_0_0_0_1_2, f2436_done_r10_1_0_0_0_1_3]
def f2436_state_r10_1_0_0_0_2 : CutState := ⟨13,[8720,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r10_1_0_0_0_2 : frontier 4 2 f2436_state_r10_1_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_2 : cutEval 4 f2436_state_r10_1_0_0_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_0_0_0_2]
  rfl
def f2436_state_r10_1_0_0_0_3 : CutState := ⟨13,[8736,4616,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_1_0_0_0_3 : frontier 4 2 f2436_state_r10_1_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r10_1_0_0_0_3 : cutEval 4 f2436_state_r10_1_0_0_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r10_1_0_0_0_3]
  rfl
end ShanDenseSearch
