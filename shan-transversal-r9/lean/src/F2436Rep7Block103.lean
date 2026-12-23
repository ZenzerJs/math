import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block102
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_4_2_0_1_3 : CutState := ⟨11,[4113,6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[2068]),(false,[164,292]),(false,[324]),(false,[592,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_4_2_0_1_3 : frontier 4 3 f2436_state_r7_1_3_4_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1_3 : cutEval 4 f2436_state_r7_1_3_4_2_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_4_2_0_1_3]
  rfl
def f2436_state_r7_1_3_4_2_0_1_4 : CutState := ⟨11,[6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r7_1_3_4_2_0_1_4 : frontier 4 3 f2436_state_r7_1_3_4_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1_4 : cutEval 4 f2436_state_r7_1_3_4_2_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_4_2_0_1_4]
  rfl
def f2436_state_r7_1_3_4_2_0_1 : CutState := ⟨12,[6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r7_1_3_4_2_0_1 : frontier 4 1 f2436_state_r7_1_3_4_2_0_1 = [f2436_state_r7_1_3_4_2_0_1_0, f2436_state_r7_1_3_4_2_0_1_1, f2436_state_r7_1_3_4_2_0_1_2, f2436_state_r7_1_3_4_2_0_1_3, f2436_state_r7_1_3_4_2_0_1_4] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1 : cutEval 4 f2436_state_r7_1_3_4_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_2_0_1]
  simp [f2436_done_r7_1_3_4_2_0_1_0, f2436_done_r7_1_3_4_2_0_1_1, f2436_done_r7_1_3_4_2_0_1_2, f2436_done_r7_1_3_4_2_0_1_3, f2436_done_r7_1_3_4_2_0_1_4]
def f2436_state_r7_1_3_4_2_0_2 : CutState := ⟨12,[6160,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[324]),(false,[592]),(false,[224,352])],0,11⟩
theorem f2436_children_r7_1_3_4_2_0_2 : frontier 4 1 f2436_state_r7_1_3_4_2_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_2 : cutEval 4 f2436_state_r7_1_3_4_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_2_0_2]
  rfl
def f2436_state_r7_1_3_4_2_0_3 : CutState := ⟨12,[9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_2_0_3 : frontier 4 1 f2436_state_r7_1_3_4_2_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_3 : cutEval 4 f2436_state_r7_1_3_4_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_2_0_3]
  rfl
def f2436_state_r7_1_3_4_2_0 : CutState := ⟨13,[9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(false,[145,529,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_2_0 : frontier 4 1 f2436_state_r7_1_3_4_2_0 = [f2436_state_r7_1_3_4_2_0_0, f2436_state_r7_1_3_4_2_0_1, f2436_state_r7_1_3_4_2_0_2, f2436_state_r7_1_3_4_2_0_3] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0 : cutEval 4 f2436_state_r7_1_3_4_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_2_0]
  simp [f2436_done_r7_1_3_4_2_0_0, f2436_done_r7_1_3_4_2_0_1, f2436_done_r7_1_3_4_2_0_2, f2436_done_r7_1_3_4_2_0_3]
def f2436_state_r7_1_3_4_2_1 : CutState := ⟨13,[9218,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530]),(false,[]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[196,324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_2_1 : frontier 4 1 f2436_state_r7_1_3_4_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_1 : cutEval 4 f2436_state_r7_1_3_4_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_2_1]
  rfl
def f2436_state_r7_1_3_4_2_2_0_0 : CutState := ⟨11,[145,6145,9224,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[196,2116]),(false,[592]),(false,[224,352,8288])],0,10⟩
theorem f2436_children_r7_1_3_4_2_2_0_0 : frontier 4 5 f2436_state_r7_1_3_4_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_2_0_0 : cutEval 4 f2436_state_r7_1_3_4_2_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_1_3_4_2_2_0_0]
  rfl
end ShanDenseSearch
