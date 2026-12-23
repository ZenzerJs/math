import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block35
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_0_3_1_1_0_3 : CutState := ⟨11,[10256,9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r1_1_0_3_1_1_0_3 : frontier 4 3 f2436_state_r1_1_0_3_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_1_0_3 : cutEval 4 f2436_state_r1_1_0_3_1_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_0_3_1_1_0_3]
  rfl
def f2436_state_r1_1_0_3_1_1_0 : CutState := ⟨12,[10256,9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r1_1_0_3_1_1_0 : frontier 4 1 f2436_state_r1_1_0_3_1_1_0 = [f2436_state_r1_1_0_3_1_1_0_0, f2436_state_r1_1_0_3_1_1_0_1, f2436_state_r1_1_0_3_1_1_0_2, f2436_state_r1_1_0_3_1_1_0_3] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_1_0 : cutEval 4 f2436_state_r1_1_0_3_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_1_0]
  simp [f2436_done_r1_1_0_3_1_1_0_0, f2436_done_r1_1_0_3_1_1_0_1, f2436_done_r1_1_0_3_1_1_0_2, f2436_done_r1_1_0_3_1_1_0_3]
def f2436_state_r1_1_0_3_1_1_1 : CutState := ⟨12,[10272,9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,2065,4113]),(false,[161,1057]),(false,[138,522,4106]),(false,[]),(false,[1058]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[164,292]),(false,[324,2116]),(false,[]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r1_1_0_3_1_1_1 : frontier 4 1 f2436_state_r1_1_0_3_1_1_1 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_1_1 : cutEval 4 f2436_state_r1_1_0_3_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_1_1]
  rfl
def f2436_state_r1_1_0_3_1_1_2 : CutState := ⟨12,[9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r1_1_0_3_1_1_2 : frontier 4 1 f2436_state_r1_1_0_3_1_1_2 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_1_2 : cutEval 4 f2436_state_r1_1_0_3_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_1_2]
  rfl
def f2436_state_r1_1_0_3_1_1 : CutState := ⟨13,[9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r1_1_0_3_1_1 : frontier 4 1 f2436_state_r1_1_0_3_1_1 = [f2436_state_r1_1_0_3_1_1_0, f2436_state_r1_1_0_3_1_1_1, f2436_state_r1_1_0_3_1_1_2] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_1 : cutEval 4 f2436_state_r1_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_1]
  simp [f2436_done_r1_1_0_3_1_1_0, f2436_done_r1_1_0_3_1_1_1, f2436_done_r1_1_0_3_1_1_2]
def f2436_state_r1_1_0_3_1_2 : CutState := ⟨13,[9248,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r1_1_0_3_1_2 : frontier 4 1 f2436_state_r1_1_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_2 : cutEval 4 f2436_state_r1_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_2]
  rfl
def f2436_state_r1_1_0_3_1_3 : CutState := ⟨13,[8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_1_0_3_1_3 : frontier 4 1 f2436_state_r1_1_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r1_1_0_3_1_3 : cutEval 4 f2436_state_r1_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1_3]
  rfl
def f2436_state_r1_1_0_3_1 : CutState := ⟨14,[8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_1_0_3_1 : frontier 4 1 f2436_state_r1_1_0_3_1 = [f2436_state_r1_1_0_3_1_0, f2436_state_r1_1_0_3_1_1, f2436_state_r1_1_0_3_1_2, f2436_state_r1_1_0_3_1_3] := by decide +kernel
theorem f2436_done_r1_1_0_3_1 : cutEval 4 f2436_state_r1_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_3_1]
  simp [f2436_done_r1_1_0_3_1_0, f2436_done_r1_1_0_3_1_1, f2436_done_r1_1_0_3_1_2, f2436_done_r1_1_0_3_1_3]
end ShanDenseSearch
