import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block35
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_3_4_2_0_0 : CutState := ⟨12,[6152,9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r7_0_3_4_2_0_0 : frontier 4 1 f2436_state_r7_0_3_4_2_0_0 = [f2436_state_r7_0_3_4_2_0_0_0, f2436_state_r7_0_3_4_2_0_0_1, f2436_state_r7_0_3_4_2_0_0_2, f2436_state_r7_0_3_4_2_0_0_3] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_0_0 : cutEval 4 f2436_state_r7_0_3_4_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_0_0]
  simp [f2436_done_r7_0_3_4_2_0_0_0, f2436_done_r7_0_3_4_2_0_0_1, f2436_done_r7_0_3_4_2_0_0_2, f2436_done_r7_0_3_4_2_0_0_3]
def f2436_state_r7_0_3_4_2_0_1 : CutState := ⟨12,[6160,9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[592]),(false,[224,352])],0,11⟩
theorem f2436_children_r7_0_3_4_2_0_1 : frontier 4 1 f2436_state_r7_0_3_4_2_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_0_1 : cutEval 4 f2436_state_r7_0_3_4_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_0_1]
  rfl
def f2436_state_r7_0_3_4_2_0_2 : CutState := ⟨12,[9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_2_0_2 : frontier 4 1 f2436_state_r7_0_3_4_2_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_0_2 : cutEval 4 f2436_state_r7_0_3_4_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_0_2]
  rfl
def f2436_state_r7_0_3_4_2_0 : CutState := ⟨13,[9217,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_2_0 : frontier 4 1 f2436_state_r7_0_3_4_2_0 = [f2436_state_r7_0_3_4_2_0_0, f2436_state_r7_0_3_4_2_0_1, f2436_state_r7_0_3_4_2_0_2] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_0 : cutEval 4 f2436_state_r7_0_3_4_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_0]
  simp [f2436_done_r7_0_3_4_2_0_0, f2436_done_r7_0_3_4_2_0_1, f2436_done_r7_0_3_4_2_0_2]
def f2436_state_r7_0_3_4_2_1 : CutState := ⟨13,[9218,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,522,2058,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292,1060]),(false,[324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_0_3_4_2_1 : frontier 4 1 f2436_state_r7_0_3_4_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_1 : cutEval 4 f2436_state_r7_0_3_4_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_1]
  rfl
def f2436_state_r7_0_3_4_2_2_0_0 : CutState := ⟨11,[145,6146,9224,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129,8225]),(false,[138,266,522]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[]),(false,[196,2116]),(false,[592]),(false,[224,8288])],0,10⟩
theorem f2436_children_r7_0_3_4_2_2_0_0 : frontier 4 1 f2436_state_r7_0_3_4_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_2_0_0 : cutEval 4 f2436_state_r7_0_3_4_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_2_0_0]
  rfl
def f2436_state_r7_0_3_4_2_2_0_1 : CutState := ⟨11,[529,6146,9224,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129,8225]),(false,[138,266,522]),(false,[]),(false,[1058,8226]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[]),(false,[2116,4164]),(false,[]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r7_0_3_4_2_2_0_1 : frontier 4 1 f2436_state_r7_0_3_4_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_2_0_1 : cutEval 4 f2436_state_r7_0_3_4_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_3_4_2_2_0_1]
  rfl
def f2436_state_r7_0_3_4_2_2_0_2 : CutState := ⟨11,[1041,6146,9224,8708,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,522]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r7_0_3_4_2_2_0_2 : frontier 4 4 f2436_state_r7_0_3_4_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_3_4_2_2_0_2 : cutEval 4 f2436_state_r7_0_3_4_2_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_3_4_2_2_0_2]
  rfl
end ShanDenseSearch
