import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block02
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_1_0_1_1_2 : CutState := ⟨12,[8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r10_0_1_0_1_1_2 : frontier 4 1 f2436_state_r10_0_1_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_1_2 : cutEval 4 f2436_state_r10_0_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1_1_2]
  rfl
def f2436_state_r10_0_1_0_1_1 : CutState := ⟨13,[8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r10_0_1_0_1_1 : frontier 4 1 f2436_state_r10_0_1_0_1_1 = [f2436_state_r10_0_1_0_1_1_0, f2436_state_r10_0_1_0_1_1_1, f2436_state_r10_0_1_0_1_1_2] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_1 : cutEval 4 f2436_state_r10_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1_1]
  simp [f2436_done_r10_0_1_0_1_1_0, f2436_done_r10_0_1_0_1_1_1, f2436_done_r10_0_1_0_1_1_2]
def f2436_state_r10_0_1_0_1_2_0 : CutState := ⟨12,[10248,8736,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_1_0_1_2_0 : frontier 4 4 f2436_state_r10_0_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_2_0 : cutEval 4 f2436_state_r10_0_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_1_0_1_2_0]
  rfl
def f2436_state_r10_0_1_0_1_2_1 : CutState := ⟨12,[10256,8736,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_1_0_1_2_1 : frontier 4 4 f2436_state_r10_0_1_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_2_1 : cutEval 4 f2436_state_r10_0_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_1_0_1_2_1]
  rfl
def f2436_state_r10_0_1_0_1_2_2 : CutState := ⟨12,[8736,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_0_1_0_1_2_2 : frontier 4 1 f2436_state_r10_0_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_2_2 : cutEval 4 f2436_state_r10_0_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1_2_2]
  rfl
def f2436_state_r10_0_1_0_1_2 : CutState := ⟨13,[8736,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r10_0_1_0_1_2 : frontier 4 1 f2436_state_r10_0_1_0_1_2 = [f2436_state_r10_0_1_0_1_2_0, f2436_state_r10_0_1_0_1_2_1, f2436_state_r10_0_1_0_1_2_2] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_2 : cutEval 4 f2436_state_r10_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1_2]
  simp [f2436_done_r10_0_1_0_1_2_0, f2436_done_r10_0_1_0_1_2_1, f2436_done_r10_0_1_0_1_2_2]
def f2436_state_r10_0_1_0_1_3 : CutState := ⟨13,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r10_0_1_0_1_3 : frontier 4 1 f2436_state_r10_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r10_0_1_0_1_3 : cutEval 4 f2436_state_r10_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1_3]
  rfl
def f2436_state_r10_0_1_0_1 : CutState := ⟨14,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r10_0_1_0_1 : frontier 4 1 f2436_state_r10_0_1_0_1 = [f2436_state_r10_0_1_0_1_0, f2436_state_r10_0_1_0_1_1, f2436_state_r10_0_1_0_1_2, f2436_state_r10_0_1_0_1_3] := by decide +kernel
theorem f2436_done_r10_0_1_0_1 : cutEval 4 f2436_state_r10_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_1_0_1]
  simp [f2436_done_r10_0_1_0_1_0, f2436_done_r10_0_1_0_1_1, f2436_done_r10_0_1_0_1_2, f2436_done_r10_0_1_0_1_3]
end ShanDenseSearch
