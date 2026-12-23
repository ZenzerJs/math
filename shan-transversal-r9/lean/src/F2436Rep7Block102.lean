import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block101
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_3_4_1_2 : CutState := ⟨13,[9224,8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,2060,4108]),(false,[]),(false,[8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_3_4_1_2 : frontier 4 2 f2436_state_r7_1_3_4_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_1_2 : cutEval 4 f2436_state_r7_1_3_4_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_1_3_4_1_2]
  rfl
def f2436_state_r7_1_3_4_1_3 : CutState := ⟨13,[9248,8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,529,1041,2065,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[]),(false,[162]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[8260]),(false,[592]),(false,[224,352])],1,11⟩
theorem f2436_children_r7_1_3_4_1_3 : frontier 4 1 f2436_state_r7_1_3_4_1_3 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_1_3 : cutEval 4 f2436_state_r7_1_3_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_1_3]
  rfl
def f2436_state_r7_1_3_4_1_4 : CutState := ⟨13,[8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_3_4_1_4 : frontier 4 1 f2436_state_r7_1_3_4_1_4 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_1_4 : cutEval 4 f2436_state_r7_1_3_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_1_4]
  rfl
def f2436_state_r7_1_3_4_1 : CutState := ⟨14,[8706,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6145,6148,6152,6160]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_3_4_1 : frontier 4 1 f2436_state_r7_1_3_4_1 = [f2436_state_r7_1_3_4_1_0, f2436_state_r7_1_3_4_1_1, f2436_state_r7_1_3_4_1_2, f2436_state_r7_1_3_4_1_3, f2436_state_r7_1_3_4_1_4] := by decide +kernel
theorem f2436_done_r7_1_3_4_1 : cutEval 4 f2436_state_r7_1_3_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_3_4_1]
  simp [f2436_done_r7_1_3_4_1_0, f2436_done_r7_1_3_4_1_1, f2436_done_r7_1_3_4_1_2, f2436_done_r7_1_3_4_1_3, f2436_done_r7_1_3_4_1_4]
def f2436_state_r7_1_3_4_2_0_0 : CutState := ⟨12,[6145,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_1_3_4_2_0_0 : frontier 4 4 f2436_state_r7_1_3_4_2_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_0 : cutEval 4 f2436_state_r7_1_3_4_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_4_2_0_0]
  rfl
def f2436_state_r7_1_3_4_2_0_1_0 : CutState := ⟨11,[145,6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[289,4129]),(false,[138,522,1034]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,268,1036]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[592,2128,4176]),(false,[])],0,10⟩
theorem f2436_children_r7_1_3_4_2_0_1_0 : frontier 4 3 f2436_state_r7_1_3_4_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1_0 : cutEval 4 f2436_state_r7_1_3_4_2_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_4_2_0_1_0]
  rfl
def f2436_state_r7_1_3_4_2_0_1_1 : CutState := ⟨11,[529,6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268]),(false,[2068,4116]),(false,[164,292]),(false,[324]),(false,[2128,4176]),(false,[352])],0,10⟩
theorem f2436_children_r7_1_3_4_2_0_1_1 : frontier 4 3 f2436_state_r7_1_3_4_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1_1 : cutEval 4 f2436_state_r7_1_3_4_2_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_3_4_2_0_1_1]
  rfl
def f2436_state_r7_1_3_4_2_0_1_2 : CutState := ⟨11,[2065,6152,9217,8708,2592,8464,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,4129]),(false,[522,1034,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,1036]),(false,[4116]),(false,[164,292]),(false,[324]),(false,[592,4176]),(false,[352])],0,10⟩
theorem f2436_children_r7_1_3_4_2_0_1_2 : frontier 4 4 f2436_state_r7_1_3_4_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r7_1_3_4_2_0_1_2 : cutEval 4 f2436_state_r7_1_3_4_2_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_3_4_2_0_1_2]
  rfl
end ShanDenseSearch
