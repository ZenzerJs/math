import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block90
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_4_2_2_0 : CutState := ⟨12,[6145,9232,8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r7_1_2_4_2_2_0 : frontier 4 1 f2436_state_r7_1_2_4_2_2_0 = [f2436_state_r7_1_2_4_2_2_0_0, f2436_state_r7_1_2_4_2_2_0_1, f2436_state_r7_1_2_4_2_2_0_2, f2436_state_r7_1_2_4_2_2_0_3] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_2_0 : cutEval 4 f2436_state_r7_1_2_4_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_2_0]
  simp [f2436_done_r7_1_2_4_2_2_0_0, f2436_done_r7_1_2_4_2_2_0_1, f2436_done_r7_1_2_4_2_2_0_2, f2436_done_r7_1_2_4_2_2_0_3]
def f2436_state_r7_1_2_4_2_2_1 : CutState := ⟨12,[6160,9232,8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[292]),(false,[196,324,2116,4164]),(false,[]),(false,[352])],0,11⟩
theorem f2436_children_r7_1_2_4_2_2_1 : frontier 4 1 f2436_state_r7_1_2_4_2_2_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_2_1 : cutEval 4 f2436_state_r7_1_2_4_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_2_1]
  rfl
def f2436_state_r7_1_2_4_2_2_2 : CutState := ⟨12,[9232,8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_4_2_2_2 : frontier 4 1 f2436_state_r7_1_2_4_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_2_2 : cutEval 4 f2436_state_r7_1_2_4_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_2_2]
  rfl
def f2436_state_r7_1_2_4_2_2 : CutState := ⟨13,[9232,8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,273,529,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_4_2_2 : frontier 4 1 f2436_state_r7_1_2_4_2_2 = [f2436_state_r7_1_2_4_2_2_0, f2436_state_r7_1_2_4_2_2_1, f2436_state_r7_1_2_4_2_2_2] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_2 : cutEval 4 f2436_state_r7_1_2_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_2]
  simp [f2436_done_r7_1_2_4_2_2_0, f2436_done_r7_1_2_4_2_2_1, f2436_done_r7_1_2_4_2_2_2]
def f2436_state_r7_1_2_4_2_3 : CutState := ⟨13,[9248,8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,4129]),(false,[138,522,1034,4106]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r7_1_2_4_2_3 : frontier 4 1 f2436_state_r7_1_2_4_2_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_3 : cutEval 4 f2436_state_r7_1_2_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_3]
  rfl
def f2436_state_r7_1_2_4_2_4 : CutState := ⟨13,[8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_2_4_2_4 : frontier 4 1 f2436_state_r7_1_2_4_2_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_2_4 : cutEval 4 f2436_state_r7_1_2_4_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2_4]
  rfl
def f2436_state_r7_1_2_4_2 : CutState := ⟨14,[8708,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6145,6148,6152,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r7_1_2_4_2 : frontier 4 1 f2436_state_r7_1_2_4_2 = [f2436_state_r7_1_2_4_2_0, f2436_state_r7_1_2_4_2_1, f2436_state_r7_1_2_4_2_2, f2436_state_r7_1_2_4_2_3, f2436_state_r7_1_2_4_2_4] := by decide +kernel
theorem f2436_done_r7_1_2_4_2 : cutEval 4 f2436_state_r7_1_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_2]
  simp [f2436_done_r7_1_2_4_2_0, f2436_done_r7_1_2_4_2_1, f2436_done_r7_1_2_4_2_2, f2436_done_r7_1_2_4_2_3, f2436_done_r7_1_2_4_2_4]
def f2436_state_r7_1_2_4_3_0_0_0 : CutState := ⟨11,[145,6145,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324]),(false,[2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r7_1_2_4_3_0_0_0 : frontier 4 4 f2436_state_r7_1_2_4_3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_0_0 : cutEval 4 f2436_state_r7_1_2_4_3_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_4_3_0_0_0]
  rfl
end ShanDenseSearch
