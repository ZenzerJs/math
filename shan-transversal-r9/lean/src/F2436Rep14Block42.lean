import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_0_1_2_0 : CutState := ⟨13,[8706,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106]),(false,[146,1042,4114]),(false,[162,1058]),(false,[194,1090]),(false,[140,268,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_0_1_2_0 : frontier 4 2 f2436_state_r14_1_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_0 : cutEval 4 f2436_state_r14_1_0_1_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_1_0_1_2_0]
  rfl
def f2436_state_r14_1_0_1_2_1_0 : CutState := ⟨12,[10248,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_0_1_2_1_0 : frontier 4 4 f2436_state_r14_1_0_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_0 : cutEval 4 f2436_state_r14_1_0_1_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_0_1_2_1_0]
  rfl
def f2436_state_r14_1_0_1_2_1_1_0 : CutState := ⟨11,[145,10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[592,1104,4176]),(false,[])],0,10⟩
theorem f2436_children_r14_1_0_1_2_1_1_0 : frontier 4 4 f2436_state_r14_1_0_1_2_1_1_0 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1_0 : cutEval 4 f2436_state_r14_1_0_1_2_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_0_1_2_1_1_0]
  rfl
def f2436_state_r14_1_0_1_2_1_1_1 : CutState := ⟨11,[529,10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,4106,8202]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,4176]),(false,[8288])],0,10⟩
theorem f2436_children_r14_1_0_1_2_1_1_1 : frontier 4 4 f2436_state_r14_1_0_1_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1_1 : cutEval 4 f2436_state_r14_1_0_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_0_1_2_1_1_1]
  rfl
def f2436_state_r14_1_0_1_2_1_1_2 : CutState := ⟨11,[1041,10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,4106,8202]),(false,[530]),(false,[8226]),(false,[1090,8258]),(false,[268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[324,2116]),(false,[208,4176]),(false,[8288])],0,10⟩
theorem f2436_children_r14_1_0_1_2_1_1_2 : frontier 4 3 f2436_state_r14_1_0_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1_2 : cutEval 4 f2436_state_r14_1_0_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_1_0_1_2_1_1_2]
  rfl
def f2436_state_r14_1_0_1_2_1_1_3 : CutState := ⟨11,[4113,10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[]),(false,[292,2084]),(false,[324,2116]),(false,[208,592,1104]),(false,[])],0,10⟩
theorem f2436_children_r14_1_0_1_2_1_1_3 : frontier 4 1 f2436_state_r14_1_0_1_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1_3 : cutEval 4 f2436_state_r14_1_0_1_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_1_1_3]
  rfl
def f2436_state_r14_1_0_1_2_1_1_4 : CutState := ⟨11,[10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104,4176]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_0_1_2_1_1_4 : frontier 4 4 f2436_state_r14_1_0_1_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1_4 : cutEval 4 f2436_state_r14_1_0_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_0_1_2_1_1_4]
  rfl
def f2436_state_r14_1_0_1_2_1_1 : CutState := ⟨12,[10256,8708,4640,1544,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104,4176]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_0_1_2_1_1 : frontier 4 1 f2436_state_r14_1_0_1_2_1_1 = [f2436_state_r14_1_0_1_2_1_1_0, f2436_state_r14_1_0_1_2_1_1_1, f2436_state_r14_1_0_1_2_1_1_2, f2436_state_r14_1_0_1_2_1_1_3, f2436_state_r14_1_0_1_2_1_1_4] := by decide +kernel
theorem f2436_done_r14_1_0_1_2_1_1 : cutEval 4 f2436_state_r14_1_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_0_1_2_1_1]
  simp [f2436_done_r14_1_0_1_2_1_1_0, f2436_done_r14_1_0_1_2_1_1_1, f2436_done_r14_1_0_1_2_1_1_2, f2436_done_r14_1_0_1_2_1_1_3, f2436_done_r14_1_0_1_2_1_1_4]
end ShanDenseSearch
