import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_3_1_0_0 : CutState := ⟨12,[10248,6145,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,1057]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[2128]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r3_1_0_3_1_0_0 : frontier 4 4 f2436_state_r3_1_0_3_1_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_0_0 : cutEval 4 f2436_state_r3_1_0_3_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_3_1_0_0]
  rfl
def f2436_state_r3_1_0_3_1_0_1 : CutState := ⟨12,[10256,6145,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104,4176]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r3_1_0_3_1_0_1 : frontier 4 4 f2436_state_r3_1_0_3_1_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_0_1 : cutEval 4 f2436_state_r3_1_0_3_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_3_1_0_1]
  rfl
def f2436_state_r3_1_0_3_1_0_2 : CutState := ⟨12,[10272,6145,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r3_1_0_3_1_0_2 : frontier 4 1 f2436_state_r3_1_0_3_1_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_0_2 : cutEval 4 f2436_state_r3_1_0_3_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_1_0_2]
  rfl
def f2436_state_r3_1_0_3_1_0_3 : CutState := ⟨12,[6145,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_1_0_3 : frontier 4 1 f2436_state_r3_1_0_3_1_0_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_0_3 : cutEval 4 f2436_state_r3_1_0_3_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_1_0_3]
  rfl
def f2436_state_r3_1_0_3_1_0 : CutState := ⟨13,[6145,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_1_0 : frontier 4 1 f2436_state_r3_1_0_3_1_0 = [f2436_state_r3_1_0_3_1_0_0, f2436_state_r3_1_0_3_1_0_1, f2436_state_r3_1_0_3_1_0_2, f2436_state_r3_1_0_3_1_0_3] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_0 : cutEval 4 f2436_state_r3_1_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_1_0]
  simp [f2436_done_r3_1_0_3_1_0_0, f2436_done_r3_1_0_3_1_0_1, f2436_done_r3_1_0_3_1_0_2, f2436_done_r3_1_0_3_1_0_3]
def f2436_state_r3_1_0_3_1_1 : CutState := ⟨13,[6148,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_1_1 : frontier 4 1 f2436_state_r3_1_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_1 : cutEval 4 f2436_state_r3_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_1_1]
  rfl
def f2436_state_r3_1_0_3_1_2_0_0 : CutState := ⟨11,[145,10256,6152,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1057,2081]),(false,[138,522,1034,8202]),(false,[530,1042]),(false,[8226]),(false,[8258]),(false,[140,268]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[592,4176]),(false,[])],0,10⟩
theorem f2436_children_r3_1_0_3_1_2_0_0 : frontier 4 3 f2436_state_r3_1_0_3_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_2_0_0 : cutEval 4 f2436_state_r3_1_0_3_1_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_0_3_1_2_0_0]
  rfl
def f2436_state_r3_1_0_3_1_2_0_1 : CutState := ⟨11,[529,10256,6152,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,522,1034,8202]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,268]),(false,[4116]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,4176]),(false,[352,2144])],0,10⟩
theorem f2436_children_r3_1_0_3_1_2_0_1 : frontier 4 4 f2436_state_r3_1_0_3_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_1_2_0_1 : cutEval 4 f2436_state_r3_1_0_3_1_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_3_1_2_0_1]
  rfl
end ShanDenseSearch
