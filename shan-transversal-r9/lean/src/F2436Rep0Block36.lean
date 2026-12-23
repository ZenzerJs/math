import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_3_2_0_0 : CutState := ⟨13,[6152,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036]),(false,[148,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324]),(false,[208,592,2128,4176]),(false,[352,2144])],1,11⟩
theorem f2436_children_r0_0_3_2_0_0 : frontier 4 5 f2436_state_r0_0_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_0 : cutEval 4 f2436_state_r0_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_3_2_0_0]
  rfl
def f2436_state_r0_0_3_2_0_1 : CutState := ⟨13,[6160,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,529]),(false,[161,545,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,1042]),(false,[]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,1044]),(false,[164,292,2084]),(false,[196,324]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_3_2_0_1 : frontier 4 2 f2436_state_r0_0_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_1 : cutEval 4 f2436_state_r0_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_3_2_0_1]
  rfl
def f2436_state_r0_0_3_2_0_2_0 : CutState := ⟨12,[10242,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[292]),(false,[324]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r0_0_3_2_0_2_0 : frontier 4 4 f2436_state_r0_0_3_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_0 : cutEval 4 f2436_state_r0_0_3_2_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_2_0_2_0]
  rfl
def f2436_state_r0_0_3_2_0_2_1_0 : CutState := ⟨11,[145,10248,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_0_3_2_0_2_1_0 : frontier 4 4 f2436_state_r0_0_3_2_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_1_0 : cutEval 4 f2436_state_r0_0_3_2_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_2_0_2_1_0]
  rfl
def f2436_state_r0_0_3_2_0_2_1_1 : CutState := ⟨11,[529,10248,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,522,1034,4106]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[292,1060]),(false,[324]),(false,[2128]),(false,[352,8288])],0,10⟩
theorem f2436_children_r0_0_3_2_0_2_1_1 : frontier 4 2 f2436_state_r0_0_3_2_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_1_1 : cutEval 4 f2436_state_r0_0_3_2_0_2_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_3_2_0_2_1_1]
  rfl
def f2436_state_r0_0_3_2_0_2_1_2 : CutState := ⟨11,[4113,10248,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034,4106]),(false,[530]),(false,[8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,2068]),(false,[164,292]),(false,[196,324]),(false,[2128]),(false,[8288])],0,10⟩
theorem f2436_children_r0_0_3_2_0_2_1_2 : frontier 4 4 f2436_state_r0_0_3_2_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_1_2 : cutEval 4 f2436_state_r0_0_3_2_0_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_3_2_0_2_1_2]
  rfl
def f2436_state_r0_0_3_2_0_2_1_3 : CutState := ⟨11,[10248,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_0_3_2_0_2_1_3 : frontier 4 3 f2436_state_r0_0_3_2_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_1_3 : cutEval 4 f2436_state_r0_0_3_2_0_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_3_2_0_2_1_3]
  rfl
def f2436_state_r0_0_3_2_0_2_1 : CutState := ⟨12,[10248,6176,9217,8708,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_0_3_2_0_2_1 : frontier 4 1 f2436_state_r0_0_3_2_0_2_1 = [f2436_state_r0_0_3_2_0_2_1_0, f2436_state_r0_0_3_2_0_2_1_1, f2436_state_r0_0_3_2_0_2_1_2, f2436_state_r0_0_3_2_0_2_1_3] := by decide +kernel
theorem f2436_done_r0_0_3_2_0_2_1 : cutEval 4 f2436_state_r0_0_3_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_3_2_0_2_1]
  simp [f2436_done_r0_0_3_2_0_2_1_0, f2436_done_r0_0_3_2_0_2_1_1, f2436_done_r0_0_3_2_0_2_1_2, f2436_done_r0_0_3_2_0_2_1_3]
end ShanDenseSearch
